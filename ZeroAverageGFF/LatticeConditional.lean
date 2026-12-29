module
public import ZeroAverageGFF.SteinChenBounds
public import ZeroAverageGFF.SpatialMarkov
public import ZeroAverageGFF.BoundaryPairs
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! # The conditional lattice field in the third Stein–Chen error term -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Set

namespace ZeroAverageGFF
variable {d : ℕ}

def distantAverage (D : Finset (Lattice d)) (x : Lattice d) (ω : Lattice d → ℝ) : ℝ :=
  ∑ z ∈ D, exitWeight (D : Set (Lattice d))ᶜ x z * ω z

def distantResidual (D : Finset (Lattice d)) (x : Lattice d) (ω : Lattice d → ℝ) : ℝ :=
  ω x - distantAverage D x ω

private theorem distant_exit_identity (hd : 3 ≤ d) (D : Finset (Lattice d))
    {x : Lattice d} (hx : x ∉ D) (y : Lattice d) :
    latticeGreen x y = killedGreen (D : Set (Lattice d))ᶜ x y +
      ∑ z ∈ D, exitWeight (D : Set (Lattice d))ᶜ x z * latticeGreen z y := by
  by_cases hD : D.Nonempty
  · obtain ⟨z, hz⟩ := hD
    let V := (D : Set (Lattice d))ᶜ
    have hV : V ⊂ Set.univ := ssubset_iff_subset_ne.mpr
      ⟨subset_univ _, fun h => (show z ∉ V from not_not_intro hz) (h ▸ Set.mem_univ z)⟩
    have hb : exteriorBoundary V ⊆ D := by
      intro y hy
      exact not_not.mp hy.1
    rw [lemma_2_5 d hd V hV x y, atExit_eq_finsetSum_exitWeight (by omega) V x hx D hb]
  · have he := Finset.not_nonempty_iff_eq_empty.mp hD
    subst D
    simp only [coe_empty, Set.compl_empty, sum_empty, add_zero]
    unfold killedGreen occupation latticeGreen
    have hstep : killedStep (Set.univ : Set (Lattice d)) = step := by
      funext f
      simp [killedStep]
    simp only [indicator_univ, hstep, transition]

/-- The residual cross-covariance with each original coordinate is the
killed Green kernel, so it vanishes at all conditioning sites. -/
theorem distantResidual_covariance (hd : 3 ≤ d) {P : LatticeLaw d}
    (hP : IsGFF latticeGreen P) (D : Finset (Lattice d))
    {x : Lattice d} (hx : x ∉ D) (y : Lattice d) :
    cov[distantResidual D x, fun ω => ω y; P.toMeasure] =
      killedGreen (D : Set (Lattice d))ᶜ x y := by
  let X (z : Lattice d) (ω : Lattice d → ℝ) := ω z
  let w := exitWeight (D : Set (Lattice d))ᶜ x
  let Y (z : Lattice d) (ω : Lattice d → ℝ) := w z * X z ω
  have hX (z : Lattice d) : MemLp (X z) 2 P.toMeasure :=
    (hP.gaussian.hasGaussianLaw_eval z).memLp_two
  have hY (z : Lattice d) : MemLp (Y z) 2 P.toMeasure := (hX z).const_mul _
  have hs : MemLp (fun ω => ∑ z ∈ D, Y z ω) 2 P.toMeasure := by
    have he : (fun ω => ∑ z ∈ D, Y z ω) = ∑ z ∈ D, Y z := by
      funext ω
      simp [Finset.sum_apply]
    rw [he]
    exact memLp_finsetSum' D fun z _ => hY z
  have hcov (z : Lattice d) : cov[X z, X y; P.toMeasure] = latticeGreen z y := by
    rw [covariance_eq_sub (hX z) (hX y)]
    simp [X, hP.centered, hP.covariance]
  change cov[fun ω => X x ω - ∑ z ∈ D, Y z ω, X y; P.toMeasure] = _
  rw [covariance_fun_sub_left (hX x) hs (hX y),
    covariance_fun_sum_left' (fun z _ => hY z) (hX y)]
  simp only [Y, covariance_const_mul_left, hcov]
  rw [distant_exit_identity hd D hx y, add_sub_cancel_right]

/-- The residual at one site is independent of the finite vector of
conditioning sites. This is the spatial Markov step in the b₃ estimate. -/
theorem distantResidual_indep (hd : 3 ≤ d) {P : LatticeLaw d}
    (hP : IsGFF latticeGreen P) (D : Finset (Lattice d))
    {x : Lattice d} (hx : x ∉ D) :
    IndepFun (distantResidual D x) (fun ω (y : D) => ω y) P.toMeasure := by
  let I := insert x D
  let j (z : D) : I := ⟨z.val, mem_insert_of_mem z.property⟩
  let i : I := ⟨x, mem_insert_self _ _⟩
  let w := exitWeight (D : Set (Lattice d))ᶜ x
  let L : (I → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj i - ∑ z : D, w z.val • ContinuousLinearMap.proj (j z)
  let M : (I → ℝ) →L[ℝ] (Unit → ℝ) × (D → ℝ) :=
    (ContinuousLinearMap.pi (fun _ : Unit => L)).prod
      (ContinuousLinearMap.pi (fun z : D => ContinuousLinearMap.proj (j z)))
  have h := (hP.gaussian.hasGaussianLaw I).map_fun M
  have he : HasGaussianLaw
      (fun ω : Lattice d → ℝ => (fun _ : Unit => distantResidual D x ω, fun z : D => ω z))
      P.toMeasure := by
    convert h using 1
    funext ω
    congr 1
    funext u
    simp [L, i, j, w, distantResidual, distantAverage, Finset.restrict_def,
      D.sum_attach (fun z => exitWeight (D : Set (Lattice d))ᶜ x z * ω z)]
  have hind := he.indepFun_of_covariance_eval fun _ y => by
    rw [distantResidual_covariance hd hP D hx,
      killedGreen_eq_zero_of_target_notMem _ _ _ (not_not_intro y.property)]
  exact hind.comp (measurable_pi_apply ()) measurable_id

/-- The conditional mean is centered Gaussian and its variance reduces
to a single weighted Green sum over the distant sites. -/
theorem distantAverage_variance (hd : 3 ≤ d) {P : LatticeLaw d}
    (hP : IsGFF latticeGreen P) (D : Finset (Lattice d))
    {x : Lattice d} (hx : x ∉ D) :
    HasGaussianLaw (distantAverage D x) P.toMeasure ∧
      (∫ ω, distantAverage D x ω ∂P.toMeasure) = 0 ∧
      Var[distantAverage D x; P.toMeasure] =
        ∑ z ∈ D, exitWeight (D : Set (Lattice d))ᶜ x z * latticeGreen x z := by
  let w := exitWeight (D : Set (Lattice d))ᶜ x
  obtain ⟨hg,hc,hv⟩ := boundaryAverage_gaussian_variance hP D w
  refine ⟨hg, hc, hv.trans ?_⟩
  apply Finset.sum_congr rfl
  intro z hz
  have he := distant_exit_identity hd D hx z
  rw [killedGreen_eq_zero_of_target_notMem _ _ _ (not_not_intro hz), zero_add] at he
  change ∑ y ∈ D, w z * w y * latticeGreen z y = w z * latticeGreen x z
  rw [he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have hs : latticeGreen z y = latticeGreen y z :=
    tsum_congr fun k => transition_symm k z y
  rw [hs, mul_assoc]

/-- The variance of the conditional mean is bounded by a uniform Green
bound at the distant sites. The walk may escape without hitting them. -/
theorem distantAverage_variance_le (hd : 3 ≤ d) {P : LatticeLaw d}
    (hP : IsGFF latticeGreen P) (D : Finset (Lattice d))
    {x : Lattice d} (hx : x ∉ D) {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ z ∈ D, latticeGreen x z ≤ C) :
    Var[distantAverage D x; P.toMeasure] ≤ C := by
  let V := (D : Set (Lattice d))ᶜ
  let w := exitWeight V x
  have hsub : exteriorBoundary V ⊆ D := fun _ hz => not_not.mp hz.1
  have hm : ∑ z ∈ D, w z ≤ 1 := by
    have he := atExit_eq_finsetSum_exitWeight (by omega : 0 < d) V x hx D hsub (fun _ => 1)
    simp only [mul_one] at he
    change ∑ z ∈ D, exitWeight V x z ≤ _
    rw [← he]
    exact (le_abs_self _).trans (abs_atExit_le (by omega : 0 < d) V x hx _ zero_lt_one
      (fun _ _ => by norm_num))
  rw [(distantAverage_variance hd hP D hx).2.2]
  calc
    _ ≤ ∑ z ∈ D, w z * C :=
      Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hG z hz)
        (exitWeight_nonneg V x z)
    _ ≤ _ := by rw [← Finset.sum_mul, ← one_mul C]; simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hm hC

/-- The variance loses the Green decay power in the distance to the
conditioning set, as required for (13). -/
theorem distantAverage_variance_decay (hd : 3 ≤ d) :
    ∃ C > 0, ∀ {P : LatticeLaw d}, IsGFF latticeGreen P →
      ∀ (D : Finset (Lattice d)) {x : Lattice d}, x ∉ D →
        ∀ {r : ℝ}, 0 < r → (∀ y ∈ D, r ≤ latticeDistance x y) →
          Var[distantAverage D x; P.toMeasure] ≤ C/r^(d-2) := by
  obtain ⟨c,C,hc,hC,hG⟩ := lemma_2_4 d hd
  have hCp := hc.trans_le hC
  refine ⟨C,hCp,?_⟩
  intro P hP D x hx r hr hdist
  apply distantAverage_variance_le hd hP D hx (by positivity)
  intro y hy
  exact (hG x y (fun h => hx (h ▸ hy))).2.trans
    (div_le_div_of_nonneg_left hCp.le (pow_pos hr _)
      (pow_le_pow_left₀ hr.le (hdist y hy) _))

/-- Conditional expectation of a height event given the distant field.
The conditional probability is the residual law shifted by the
first-exit average. -/
theorem lattice_condExp_distant (hd : 3 ≤ d) {P : LatticeLaw d}
    (hP : IsGFF latticeGreen P) (D : Finset (Lattice d))
    {x : Lattice d} (hx : x ∉ D) {H : Set ℝ} (hH : MeasurableSet H) :
    let Y (ω : Lattice d → ℝ) (z : D) := ω z
    P.toMeasure[({ω : Lattice d → ℝ | ω x ∈ H}).indicator (fun _ => (1 : ℝ)) |
      MeasurableSpace.comap Y inferInstance] =ᵐ[P.toMeasure]
      fun ω => (P.toMeasure.map (distantResidual D x)).real
        {r | r + distantAverage D x ω ∈ H} := by
  let Y (ω : Lattice d → ℝ) (z : D) := ω z
  let R := distantResidual D x
  let m (a : D → ℝ) := ∑ z : D, exitWeight (D : Set (Lattice d))ᶜ x z.val * a z
  have hm : Measurable m := by dsimp [m]; fun_prop
  have hmY (ω) : m (Y ω) = distantAverage D x ω := by
    simp [m, Y, distantAverage, D.sum_attach (fun z => exitWeight (D : Set (Lattice d))ᶜ x z * ω z)]
  have hY : Measurable Y := Measurable.of_eval fun _ => measurable_pi_apply _
  have hR : Measurable R := (measurable_pi_apply x).sub
    (Finset.measurable_sum D fun _ _ => measurable_const.mul (measurable_pi_apply _))
  let f (p : (D → ℝ) × ℝ) := {q : (D → ℝ) × ℝ | q.2 + m q.1 ∈ H}.indicator (fun _ => (1 : ℝ)) p
  have hfset : MeasurableSet {q : (D → ℝ) × ℝ | q.2 + m q.1 ∈ H} :=
    (measurable_snd.add (hm.comp measurable_fst)) hH
  have hf : Measurable f := measurable_const.indicator hfset
  have he (ω : Lattice d → ℝ) :
      f (Y ω, R ω) = {ω : Lattice d → ℝ | ω x ∈ H}.indicator (fun _ => (1 : ℝ)) ω := by
    have hs : R ω + m (Y ω) = ω x := by
      rw [hmY]
      exact sub_add_cancel _ _
    unfold f
    by_cases h : ω x ∈ H
    · rw [indicator_of_mem (show (Y ω,R ω) ∈ _ from by change R ω + m (Y ω) ∈ H; rwa [hs]),
        indicator_of_mem (show ω ∈ {ω | ω x ∈ H} from h)]
    · rw [indicator_of_notMem (show (Y ω,R ω) ∉ _ from by change R ω + m (Y ω) ∉ H; rwa [hs]),
        indicator_of_notMem (show ω ∉ {ω | ω x ∈ H} from h)]
  have hi : Integrable (fun ω => f (Y ω, R ω)) P.toMeasure := by
    simp_rw [he]
    exact (integrable_const _).indicator ((measurable_pi_apply x) hH)
  have h := condExp_prod_ae_eq_integral_condDistrib hY hR.aemeasurable hf.stronglyMeasurable hi
  have hind := (distantResidual_indep hd hP D hx).symm
  have hprod := hind.map_prod_eq_prod_map_map hY.aemeasurable hR.aemeasurable
  let κ := Kernel.const (D → ℝ) (P.toMeasure.map R)
  have hκ : P.toMeasure.map (fun ω => (Y ω, R ω)) = (P.toMeasure.map Y) ⊗ₘ κ := by
    rw [Measure.compProd_const]
    exact hprod
  have hk : condDistrib R Y P.toMeasure =ᵐ[P.toMeasure.map Y] κ :=
    condDistrib_ae_eq_of_measure_eq_compProd hY.aemeasurable hR.aemeasurable hκ
  have hk' : ∀ᵐ ω ∂P.toMeasure, condDistrib R Y P.toMeasure (Y ω) = κ (Y ω) :=
    ae_of_ae_map hY.aemeasurable hk
  simp_rw [he] at h
  filter_upwards [h, hk'] with ω hω hκω
  rw [hω, hκω, Kernel.const_apply]
  have hset : MeasurableSet {r : ℝ | r + distantAverage D x ω ∈ H} :=
    (measurable_id.add measurable_const) hH
  change (∫ r, f (Y ω,r) ∂P.toMeasure.map R) = _
  have he' (r : ℝ) : f (Y ω,r) =
      {r | r + distantAverage D x ω ∈ H}.indicator (fun _ => (1 : ℝ)) r := by
    unfold f
    by_cases h : r + distantAverage D x ω ∈ H
    · rw [indicator_of_mem (show (Y ω,r) ∈ _ from by change r + m (Y ω) ∈ H; rwa [hmY]),
        indicator_of_mem (show r ∈ {r | r + distantAverage D x ω ∈ H} from h)]
    · rw [indicator_of_notMem (show (Y ω,r) ∉ _ from by change r + m (Y ω) ∉ H; rwa [hmY]),
        indicator_of_notMem (show r ∉ {r | r + distantAverage D x ω ∈ H} from h)]
  simp_rw [he', integral_indicator_const (1 : ℝ) hset, smul_eq_mul, mul_one]
  rfl

/-- The conditional residual has the killed diagonal variance, equal to
the original site variance minus the conditional mean variance. -/
theorem distantResidual_law (hd : 3 ≤ d) {P : LatticeLaw d}
    (hP : IsGFF latticeGreen P) (D : Finset (Lattice d))
    {x : Lattice d} (hx : x ∉ D) :
    P.toMeasure.map (distantResidual D x) =
      gaussianReal 0 (variance d - Var[distantAverage D x; P.toMeasure]).toNNReal := by
  let V := (D : Set (Lattice d))ᶜ
  let w := exitWeight V
  let R := distantResidual D x
  have hg : HasGaussianLaw R P.toMeasure :=
    (residualField_isGaussianProcess hP D w).hasGaussianLaw_eval x
  obtain ⟨hm, hv⟩ := residualField_moments hP D w
  have hm' : (∫ ω, R ω ∂P.toMeasure) = 0 := hm x
  have hk : residualKernel D latticeGreen w x x = killedGreen V x x := by
    have hsym (y z : Lattice d) : latticeGreen y z = latticeGreen z y :=
      tsum_congr fun k => transition_symm k y z
    unfold residualKernel
    apply residual_covariance_of_exit_identity D latticeGreen hsym w x x _ 0
    · rw [distant_exit_identity hd D hx x, add_sub_cancel_right, sub_zero]
    · intro z hz
      rw [distant_exit_identity hd D hx z, add_sub_cancel_right, neg_zero]
      exact killedGreen_eq_zero_of_target_notMem V x z (not_not_intro hz)
    · exact zero_mul _
  have hvar : Var[R; P.toMeasure] = killedGreen V x x := by
    rw [variance_eq_integral hg.aemeasurable, hm']
    simpa only [R, distantResidual, distantAverage, sub_zero, sq] using (hv x x).trans hk
  have he := distant_exit_identity hd D hx x
  rw [latticeGreen_self] at he
  have hmeanVar := (distantAverage_variance hd hP D hx).2.2
  have he' : killedGreen V x x = variance d - Var[distantAverage D x; P.toMeasure] := by
    rw [hmeanVar]
    have hs : (∑ z ∈ D, w x z * latticeGreen x z) =
        ∑ z ∈ D, w x z * latticeGreen z x :=
      Finset.sum_congr rfl fun z _ => congrArg (w x z * ·) (tsum_congr fun k => transition_symm k x z)
    rw [hs]
    exact eq_sub_of_add_eq he.symm
  change P.toMeasure.map R = _
  rw [hg.map_eq_gaussianReal, hm', hvar, he']

/-- The large-shift Gaussian estimate used in (13), before substituting
the polylogarithmic distance and the moving threshold. -/
theorem distantAverage_tail (hd : 3 ≤ d) :
    ∃ C > 0, ∀ {P : LatticeLaw d}, IsGFF latticeGreen P →
      ∀ (D : Finset (Lattice d)) {x : Lattice d}, x ∉ D →
        ∀ {r u : ℝ}, 0 < r → 0 ≤ u → (∀ y ∈ D, r ≤ latticeDistance x y) →
          prob P {ω | u ≤ |distantAverage D x ω|} ≤
            2 * Real.exp (-u^2/(2*(C/r^(d-2)))) := by
  obtain ⟨C,hC,hv⟩ := distantAverage_variance_decay hd
  refine ⟨C,hC,?_⟩
  intro P hP D x hx r u hr hu hdist
  obtain ⟨hg,hm,_⟩ := distantAverage_variance hd hP D hx
  exact gaussian_abs_tail hg hm (by positivity) hu (hv hP D hx hr hdist)

/-- Conditioning on all sites outside a local Stein–Chen neighborhood
makes the variance of the conditional mean at most C/r^(d−2). -/
theorem latticeDependence_conditionalMean_variance (hd : 3 ≤ d) :
    ∃ C > 0, ∀ {P : LatticeLaw d}, IsGFF latticeGreen P →
      ∀ {n : ℕ+} (I : Finset (Torus d n)) (x : Torus d n) {r : ℝ}, 0 < r →
        let D := (I \ latticeDependenceNeighbors I x r).image liftSite
        liftSite x ∉ D ∧ Var[distantAverage D (liftSite x); P.toMeasure] ≤ C/r^(d-2) := by
  classical
  obtain ⟨C,hC,h⟩ := distantAverage_variance_decay hd
  refine ⟨C,hC,?_⟩
  intro P hP n I x r hr
  dsimp only
  let D := (I \ latticeDependenceNeighbors I x r).image liftSite
  have hne : liftSite x ∉ D := by
    rintro hz
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hz
    have hyx := liftSite_injective he
    subst y
    obtain ⟨hx,hnot⟩ := Finset.mem_sdiff.mp hy
    apply hnot
    exact Finset.mem_filter.mpr ⟨hx, fun i => by simp [hr.le]⟩
  refine ⟨hne,h hP D hne hr ?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hzI,hzN⟩ := Finset.mem_sdiff.mp hz
  change z ∉ I.filter _ at hzN
  have hfar : ∃ i, r < |(liftSite z i : ℝ) - (liftSite x i : ℝ)| := by
    by_contra! hnear
    exact hzN (Finset.mem_filter.mpr ⟨hzI,hnear⟩)
  obtain ⟨i,hi⟩ := hfar
  apply hi.le.trans
  unfold latticeDistance
  rw [abs_sub_comm, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun j => ((liftSite x j : ℝ)-(liftSite z j : ℝ))^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

end ZeroAverageGFF
