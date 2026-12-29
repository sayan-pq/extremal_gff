module
public import ZeroAverageGFF.TorusCovariance
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Centered Gaussian fields with finite covariance matrices -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace ZeroAverageGFF
variable {S : Type} [Fintype S] [DecidableEq S]

def euclideanCoordinates : EuclideanSpace ℝ S ≃L[ℝ] (S → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : S => ℝ)

def finiteGaussianLaw (G : Matrix S S ℝ) : ProbabilityMeasure (S → ℝ) :=
  (multivariateGaussian 0 G).toProbabilityMeasure.map euclideanCoordinates

private def euclideanEval (x : S) : EuclideanSpace ℝ S →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj x).comp euclideanCoordinates.toContinuousLinearMap

theorem finiteGaussianLaw_isGFF (G : Matrix S S ℝ) (hG : G.PosSemidef) :
    IsGFF G (finiteGaussianLaw G) := by
  classical
  let M := multivariateGaussian (0 : EuclideanSpace ℝ S) G
  let L : EuclideanSpace ℝ S ≃L[ℝ] (S → ℝ) := euclideanCoordinates
  have idG : HasGaussianLaw (id : EuclideanSpace ℝ S → EuclideanSpace ℝ S) M :=
    IsGaussian.hasGaussianLaw_id
  have hm : (finiteGaussianLaw G).toMeasure = M.map L := by
    unfold finiteGaussianLaw
    rw [ProbabilityMeasure.toMeasure_map]
    rfl
  have centered (x : S) : (∫ z : EuclideanSpace ℝ S, z x ∂M) = 0 := by
    change (∫ z, euclideanEval x z ∂M) = 0
    calc
      _ = euclideanEval x (∫ z, z ∂M) := (euclideanEval x).integral_comp_comm idG.integrable
      _ = _ := by unfold M; rw [integral_id_multivariateGaussian, map_zero]
  constructor
  · constructor
    intro I
    let E : EuclideanSpace ℝ S →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi fun i : I => euclideanEval i
    have h := idG.map_fun E
    have hr : Measurable (fun ω : S → ℝ => I.restrict ω) :=
      Measurable.of_eval fun i => measurable_pi_apply i.val
    refine ⟨hr.aemeasurable, ?_⟩
    rw [hm, Measure.map_map hr L.continuous.measurable]
    exact h.isGaussian_map
  · intro x
    rw [hm, integral_map L.continuous.aemeasurable (measurable_pi_apply x).aestronglyMeasurable]
    exact centered x
  · intro x y
    have hmxy : Measurable (fun ω : S → ℝ => ω x * ω y) :=
      (measurable_pi_apply x).mul (measurable_pi_apply y)
    rw [hm, integral_map L.continuous.aemeasurable hmxy.aestronglyMeasurable]
    have hx := (idG.map_fun (euclideanEval x)).memLp_two
    have hy := (idG.map_fun (euclideanEval y)).memLp_two
    change MemLp (fun z : EuclideanSpace ℝ S => z x) 2 M at hx
    change MemLp (fun z : EuclideanSpace ℝ S => z y) 2 M at hy
    have h := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ S)) hG x y
    change cov[fun z : EuclideanSpace ℝ S => z x, fun z : EuclideanSpace ℝ S => z y; M] = _ at h
    rw [covariance_eq_sub hx hy, centered x, centered y, zero_mul, sub_zero] at h
    exact h

theorem torusExistence : TorusExistence := by
  intro d hd
  exact ⟨fun n => finiteGaussianLaw (fun x y : Torus d n => torusGreen x y),
    fun _ => finiteGaussianLaw_isGFF _ (torusGreen_posSemidef hd)⟩


/-- The finite Gaussian laws are consistent under restriction of the covariance
matrix to a smaller finite set of sites. -/
theorem finiteGaussianLaw_restrict {X : Type} [DecidableEq X] {I J : Finset X}
    (hJI : J ⊆ I) (G : Matrix I I ℝ) (hG : G.PosSemidef) :
    (finiteGaussianLaw G).map (fun f (j : J) => f ⟨j.val, hJI j.property⟩) =
      finiteGaussianLaw (G.submatrix (fun j : J => ⟨j.val, hJI j.property⟩)
        (fun j : J => ⟨j.val, hJI j.property⟩)) := by
  let r : (I → ℝ) → (J → ℝ) := fun f j => f ⟨j.val, hJI j.property⟩
  let G' := G.submatrix (fun j : J => ⟨j.val, hJI j.property⟩)
    (fun j : J => ⟨j.val, hJI j.property⟩)
  have hr : Measurable r := Measurable.of_eval fun j => measurable_pi_apply (⟨j.val, hJI j.property⟩ : I)
  have hI : Measurable (euclideanCoordinates (S := I)) :=
    euclideanCoordinates.continuous.measurable
  have hJ : Measurable (euclideanCoordinates (S := J)) :=
    euclideanCoordinates.continuous.measurable
  have h := measurePreserving_restrict₂_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ I)) hG hJI
  apply Subtype.ext
  change ((multivariateGaussian 0 G).map euclideanCoordinates).map r =
    (multivariateGaussian 0 G').map euclideanCoordinates
  rw [Measure.map_map hr hI]
  have he : r ∘ euclideanCoordinates = euclideanCoordinates ∘ EuclideanSpace.restrict₂ hJI := rfl
  rw [he, ← Measure.map_map hJ h.measurable, h.map_eq]
  rfl

/-- A centered Gaussian law on a finite set of coordinates is uniquely
determined by its covariance matrix. -/
theorem finite_isGFF_unique {G : S → S → ℝ} {P Q : ProbabilityMeasure (S → ℝ)}
    (hP : IsGFF G P) (hQ : IsGFF G Q) : P = Q := by
  have gaussian (M : ProbabilityMeasure (S → ℝ)) (hM : IsGFF G M) :
      IsGaussian M.toMeasure := by
    let I : Finset S := Finset.univ
    let L : (I → ℝ) →L[ℝ] (S → ℝ) :=
      ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj ⟨x, Finset.mem_univ x⟩
    have h : HasGaussianLaw (id : (S → ℝ) → (S → ℝ)) M.toMeasure :=
      (hM.gaussian.hasGaussianLaw Finset.univ).map_fun L
    simpa only [Measure.map_id] using h.isGaussian_map
  let : IsGaussian P.toMeasure := gaussian P hP
  let : IsGaussian Q.toMeasure := gaussian Q hQ
  have mean (M : ProbabilityMeasure (S → ℝ)) [IsGaussian M.toMeasure]
      (hM : IsGFF G M) : (∫ ω, id ω ∂M.toMeasure) = 0 := by
    funext x
    let L : (S → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj x
    change L (∫ ω, id ω ∂M.toMeasure) = 0
    rw [← L.integral_comp_comm IsGaussian.hasGaussianLaw_id.integrable]
    exact hM.centered x
  have evalCov (M : ProbabilityMeasure (S → ℝ)) (hM : IsGFF G M) (x y : S) :
      cov[fun ω => ω x, fun ω => ω y; M.toMeasure] = G x y := by
    rw [covariance_eq_sub (hM.gaussian.hasGaussianLaw_eval x).memLp_two
      (hM.gaussian.hasGaussianLaw_eval y).memLp_two]
    simp [hM.centered, hM.covariance]
  have dualCov (M : ProbabilityMeasure (S → ℝ)) [IsGaussian M.toMeasure]
      (hM : IsGFF G M) (L K : StrongDual ℝ (S → ℝ)) :
      covarianceBilinDual M.toMeasure L K =
        ∑ x, ∑ y, L (Pi.single x 1) * (K (Pi.single y 1) * G x y) := by
    have expand (A : StrongDual ℝ (S → ℝ)) (ω : S → ℝ) :
        A ω = ∑ x, A (Pi.single x 1) * ω x := by
      have e : (∑ x, ω x • Pi.single x (1 : ℝ)) = ω := by
        ext x
        simp [Finset.sum_apply, Pi.single_apply]
      calc
        A ω = A (∑ x, ω x • Pi.single x (1 : ℝ)) := congrArg A e.symm
        _ = _ := by simp [mul_comm]
    rw [covarianceBilinDual_apply (IsGaussian.hasGaussianLaw_id.memLp_two)]
    change cov[(L : (S → ℝ) → ℝ), (K : (S → ℝ) → ℝ); M.toMeasure] = _
    conv_lhs =>
      arg 1
      rw [show (L : (S → ℝ) → ℝ) = _ from funext (expand L)]
    conv_lhs =>
      arg 2
      rw [show (K : (S → ℝ) → ℝ) = _ from funext (expand K)]
    rw [covariance_fun_sum_fun_sum]
    · simp only [covariance_const_mul_left, covariance_const_mul_right, evalCov M hM]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    · intro x
      exact (hM.gaussian.hasGaussianLaw_eval x).memLp_two.const_mul _
    · intro y
      exact (hM.gaussian.hasGaussianLaw_eval y).memLp_two.const_mul _
  apply Subtype.ext
  apply IsGaussian.ext_covarianceBilinDual ((mean P hP).trans (mean Q hQ).symm)
  ext L K
  rw [dualCov P hP, dualCov Q hQ]

end ZeroAverageGFF
