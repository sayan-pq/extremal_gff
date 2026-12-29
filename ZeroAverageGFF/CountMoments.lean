module
public import ZeroAverageGFF.PoissonCountLimit

/-! # Mixed moments determine a probability measure on a finite cube -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal NNReal

namespace ZeroAverageGFF

private def cubeCoordinate {J : Type*} (j : J) : C((J → unitInterval), ℝ) :=
  ⟨fun x => x j, continuous_subtypeVal.comp (continuous_apply j)⟩

theorem probability_eq_of_cube_moments {J : Type*} [Fintype J]
    {P Q : ProbabilityMeasure (J → unitInterval)}
    (hm : ∀ m : J → ℕ,
      (∫ x, ∏ j, (x j : ℝ)^m j ∂P.toMeasure) =
        ∫ x, ∏ j, (x j : ℝ)^m j ∂Q.toMeasure) :
    P = Q := by
  classical
  let S := range (cubeCoordinate (J := J))
  let A := Algebra.adjoin ℝ S
  have hs : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨j,hj⟩ : ∃ j, x j ≠ y j := by
      by_contra! h
      exact hxy (funext h)
    exact ⟨cubeCoordinate j, ⟨_, Algebra.subset_adjoin (mem_range_self j), rfl⟩,
      fun h => hj (Subtype.ext h)⟩
  have hmonom (f) (hf : f ∈ Submonoid.closure S) :
      ∃ m : J → ℕ, ∀ x, f x = ∏ j, (x j : ℝ)^m j := by
    induction hf using Submonoid.closure_induction with
    | mem f hf =>
      obtain ⟨j,rfl⟩ := hf
      refine ⟨fun k => if k = j then 1 else 0, fun x => ?_⟩
      simp [cubeCoordinate, Finset.prod_ite_eq, eq_comm]
    | one => exact ⟨fun _ => 0, fun _ => by simp⟩
    | mul f g _ _ hf hg =>
      obtain ⟨m,hm⟩ := hf
      obtain ⟨n,hn⟩ := hg
      refine ⟨m+n, fun x => ?_⟩
      change f x * g x = ∏ j, (x j : ℝ)^(m j+n j)
      simp only [hm x, hn x, pow_add, Finset.prod_mul_distrib]
  have hi (R : ProbabilityMeasure (J → unitInterval)) (f : C((J → unitInterval), ℝ)) :
      Integrable f R.toMeasure :=
    (integrable_const ‖f‖).mono' f.continuous.measurable.aestronglyMeasurable
      (Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm f x)
  have h (f : C((J → unitInterval), ℝ)) (hf : f ∈ A) :
      (∫ x, f x ∂P.toMeasure) = ∫ x, f x ∂Q.toMeasure := by
    change f ∈ (Algebra.adjoin ℝ S).toSubmodule at hf
    rw [Algebra.adjoin_eq_span] at hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨m,he⟩ := hmonom f hf
      simpa only [he] using hm m
    | zero => simp
    | add f g _ _ hf hg =>
      simp only [add_apply, integral_add (hi _ _) (hi _ _), hf, hg]
    | smul r f _ hf =>
      simp only [smul_apply, smul_eq_mul, integral_const_mul, hf]
  have ht : Tendsto (fun _ : ℕ => P) atTop (𝓝 Q) :=
    probability_tendsto_of_separating_subalgebra A hs fun f hf => h f hf ▸ tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds ht

private def countUnit (x : ℝ≥0∞) : unitInterval :=
  ⟨countExp x, countExp_nonneg x, countExp_le_one x⟩

private theorem countUnit_measurable : Measurable countUnit :=
  continuous_countExp.measurable.subtype_mk

private theorem countUnit_injective : Function.Injective countUnit :=
  fun _ _ h => countExp_injective (congrArg Subtype.val h)

private theorem poisson_countExp_moment (r : ℝ≥0) (m : ℕ) :
    (∫ n : ℕ, countExp (n : ℝ≥0∞)^m ∂poissonMeasure r) =
      Real.exp ((r : ℝ)*(Real.exp (-(m : ℝ))-1)) := by
  rw [integral_poissonMeasure]
  have he (n : ℕ) : countExp (n : ℝ≥0∞)^m = Real.exp (-(m : ℝ))^n := by
    rw [countExp_of_ne_top (by finiteness), ENNReal.toReal_natCast,
      ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    congr 1
    ring
  simp_rw [he, smul_eq_mul, ← poissonMeasure_real_singleton]
  exact poisson_power_series _ _

/-- The assembled law has independent Poisson counts with the prescribed
intensities on all disjoint finite-intensity Borel sets. -/
theorem boxPoissonLaw_isPoisson (d : ℕ) : IsPoisson (boxIntensity d) (boxPoissonLaw d) := by
  intro k A hm hfin hd m
  let r (j : Fin k) := (boxIntensity d (A j)).toNNReal
  let P := boxPoissonLaw d
  let R : ProbabilityMeasure (Fin k → ℕ) :=
    (Measure.pi (fun j => poissonMeasure (r j))).toProbabilityMeasure
  let e (ν : BoxProcess d) (j : Fin k) := countUnit (ν.μ (A j))
  let e' (x : Fin k → ℕ) (j : Fin k) := countUnit (x j : ℝ≥0∞)
  have he : Measurable e := Measurable.of_eval fun j =>
    countUnit_measurable.comp (measurable_height_counts (A j) (hm j))
  have he' : Measurable e' := Measurable.of_eval fun j =>
    (Measurable.of_discrete (f := fun n : ℕ => countUnit (n : ℝ≥0∞))).comp (measurable_pi_apply j)
  have hmap : P.map e = R.map e' := by
    apply probability_eq_of_cube_moments
    intro a
    have hg : Measurable (fun x : Fin k → unitInterval => ∏ j, (x j : ℝ)^a j) :=
      Finset.measurable_prod _ fun j _ =>
        (measurable_subtypeVal.comp (measurable_pi_apply j)).pow_const _
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      integral_map he.aemeasurable hg.aestronglyMeasurable,
      integral_map he'.aemeasurable hg.aestronglyMeasurable]
    change (∫ ν, ∏ j, countExp (ν.μ (A j))^a j ∂P.toMeasure) =
      ∫ x, ∏ j, countExp (x j : ℝ≥0∞)^a j ∂Measure.pi (fun j => poissonMeasure (r j))
    rw [boxPoissonLaw_count_moments A a hm hd hfin,
      integral_fintype_prod_eq_prod (f := fun j (n : ℕ) => countExp (n : ℝ≥0∞)^a j)]
    simp_rw [poisson_countExp_moment, ← Real.exp_sum]
    congr 1
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change -((boxIntensity d).real (A j) * (1-Real.exp (-(a j : ℝ)))) =
      (boxIntensity d).real (A j) * (Real.exp (-(a j : ℝ))-1)
    ring
  let b : Fin k → unitInterval := e' m
  have hb : MeasurableSet ({b} : Set (Fin k → unitInterval)) := measurableSet_singleton _
  have hpre : e ⁻¹' {b} = {ν | ∀ j, ν.μ (A j) = (m j : ℝ≥0∞)} := by
    ext ν
    change e ν = b ↔ _
    constructor
    · intro h j
      exact countUnit_injective (congrFun h j)
    · intro h
      exact funext fun j => congrArg countUnit (h j)
  have hpre' : e' ⁻¹' {b} = Set.pi univ (fun j => {m j}) := by
    ext x
    change e' x = b ↔ _
    constructor
    · intro h j _
      exact_mod_cast (countUnit_injective (congrFun h j) : (x j : ℝ≥0∞) = (m j : ℝ≥0∞))
    · intro h
      exact funext fun j => congrArg (fun n : ℕ => countUnit (n : ℝ≥0∞)) (h j (mem_univ _))
  have hprob := congrArg (fun Q : ProbabilityMeasure (Fin k → unitInterval) =>
    Q.toMeasure {b}) hmap
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply he hb, Measure.map_apply he' hb, hpre, hpre'] at hprob
  rw [prob, Measure.real, hprob]
  change ((Measure.pi (fun j => poissonMeasure (r j))) (Set.pi univ (fun j => {m j}))).toReal = _
  rw [Measure.pi_pi, ENNReal.toReal_prod]
  simp_rw [← measureReal_def, poissonMeasure_real_singleton]
  rfl

theorem equation5 : Equation5 := by
  intro d hd L hL
  exact ⟨boxPoissonLaw d, boxPoissonLaw_isPoisson d, lattice_tendsto_boxPoissonLaw hd hL⟩

end ZeroAverageGFF
