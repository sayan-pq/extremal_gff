module
public import ZeroAverageGFF.FiniteGaussian
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

/-! # Gaussian laws on the full coordinate space from consistent finite laws -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace ZeroAverageGFF

theorem finiteGaussian_isGaussian {S : Type} [Fintype S] [DecidableEq S]
    (G : Matrix S S ℝ) : IsGaussian (finiteGaussianLaw G).toMeasure := by
  change IsGaussian ((multivariateGaussian (0 : EuclideanSpace ℝ S) G).map euclideanCoordinates)
  exact isGaussian_map_of_measurable (L := euclideanCoordinates.toContinuousLinearMap)
    euclideanCoordinates.continuous.measurable

theorem exists_gaussian_of_finite_covariances {S : Type} [DecidableEq S]
    (G : S → S → ℝ)
    (hG : ∀ I : Finset S, Matrix.PosSemidef ((fun i j : I => G i j) : Matrix I I ℝ)) :
    ∃ P : ProbabilityMeasure (S → ℝ), IsGFF G P := by
  let P := fun I : Finset S => finiteGaussianLaw ((fun i j : I => G i j) : Matrix I I ℝ)
  let M := fun I => (P I).toMeasure
  have hM : IsProjectiveMeasureFamily (α := fun _ : S => ℝ) M := by
    intro I J hJI
    exact (congrArg ProbabilityMeasure.toMeasure
      (finiteGaussianLaw_restrict hJI ((fun i j : I => G i j) : Matrix I I ℝ) (hG I))).symm
  have (I : Finset S) : IsProbabilityMeasure (M I) := inferInstanceAs (IsProbabilityMeasure (P I).toMeasure)
  let L := projectiveLimit (α := fun _ : S => ℝ) M hM
  have hL : IsProjectiveLimit (α := fun _ : S => ℝ) L M := isProjectiveLimit_projectiveLimit hM
  refine ⟨L.toProbabilityMeasure, ?_⟩
  constructor
  · constructor
    intro I
    have hr : Measurable (I.restrict : (S → ℝ) → (I → ℝ)) :=
      Measurable.of_eval fun i => measurable_pi_apply i.val
    refine ⟨hr.aemeasurable, ?_⟩
    change IsGaussian (L.map I.restrict)
    rw [hL I]
    exact finiteGaussian_isGaussian _
  · intro x
    let I : Finset S := {x}
    let i : I := ⟨x, by simp [I]⟩
    have hr : Measurable (I.restrict : (S → ℝ) → (I → ℝ)) :=
      Measurable.of_eval fun j => measurable_pi_apply j.val
    have he := (finiteGaussianLaw_isGFF _ (hG I)).centered i
    change (∫ ω : I → ℝ, ω i ∂M I) = 0 at he
    rw [← hL I, integral_map hr.aemeasurable (measurable_pi_apply i).aestronglyMeasurable] at he
    exact he
  · intro x y
    let I : Finset S := {x, y}
    let i : I := ⟨x, by simp [I]⟩
    let j : I := ⟨y, by simp [I]⟩
    have hr : Measurable (I.restrict : (S → ℝ) → (I → ℝ)) :=
      Measurable.of_eval fun v => measurable_pi_apply v.val
    have hf : Measurable (fun ω : I → ℝ => ω i * ω j) :=
      (measurable_pi_apply i).mul (measurable_pi_apply j)
    have he := (finiteGaussianLaw_isGFF _ (hG I)).covariance i j
    change (∫ ω : I → ℝ, ω i * ω j ∂M I) = G x y at he
    rw [← hL I, integral_map hr.aemeasurable hf.aestronglyMeasurable] at he
    exact he

def LatticeGreenPositive : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ I : Finset (Lattice d),
    Matrix.PosSemidef ((fun i j : I => latticeGreen i.val j.val) : Matrix I I ℝ)

theorem latticeExistence_of_positive (h : LatticeGreenPositive) : LatticeExistence :=
  fun d hd => exists_gaussian_of_finite_covariances latticeGreen (h d hd)

end ZeroAverageGFF
