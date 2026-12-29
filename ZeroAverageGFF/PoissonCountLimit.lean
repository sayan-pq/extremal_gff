module
public import ZeroAverageGFF.PoissonCounts
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Joint count moments for all height slabs -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace ZeroAverageGFF

/-- Embed counts in the unit interval, with an infinite count mapped to zero. -/
def countExp (x : ℝ≥0∞) : ℝ :=
  (EReal.exp (-(x : EReal))).toReal

private theorem countExp_ennreal_le_one (x : ℝ≥0∞) : EReal.exp (-(x : EReal)) ≤ 1 :=
  EReal.exp_le_one_iff.mpr (EReal.neg_le_zero.mpr (EReal.coe_ennreal_nonneg x))

theorem countExp_nonneg (x : ℝ≥0∞) : 0 ≤ countExp x := ENNReal.toReal_nonneg

theorem countExp_le_one (x : ℝ≥0∞) : countExp x ≤ 1 := by
  simpa only [countExp, ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top (countExp_ennreal_le_one x)

theorem continuous_countExp : Continuous countExp := by
  have hc : Continuous (fun x : ℝ≥0∞ => EReal.exp (-(x : EReal))) :=
    ENNReal.continuous_exp.comp continuous_coe_ennreal_ereal.neg
  exact ENNReal.continuousOn_toReal.comp_continuous hc
    (fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (countExp_ennreal_le_one x))

theorem countExp_injective : Function.Injective countExp := by
  intro x y h
  have hfin (z) := ne_top_of_le_ne_top ENNReal.one_ne_top (countExp_ennreal_le_one z)
  have he := congrArg ENNReal.ofReal h
  simp only [countExp, ENNReal.ofReal_toReal (hfin _)] at he
  exact EReal.coe_ennreal_injective (neg_injective (EReal.exp_strictMono.injective he))

theorem countExp_of_ne_top {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    countExp x = Real.exp (-x.toReal) := by
  unfold countExp
  rw [← EReal.coe_ennreal_toReal hx, ← EReal.coe_neg, EReal.exp_coe,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

private theorem slabAtoms_measure_lt_top {d n : ℕ} (s : SlabSample d n) (A : Set (BoxE d)) :
    (slabAtoms s).μ A < ⊤ := by
  have : IsFiniteMeasure (slabAtoms s).μ := by unfold slabAtoms PointMeasure.atoms; infer_instance
  exact measure_lt_top _ _

private theorem tendsto_slab_prefix_count {d : ℕ} (s : SlabSamples d) {A : Set (BoxE d)}
    (hm : MeasurableSet A) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N+1), (slabAtoms (s n)).μ A)
      atTop (𝓝 ((assembleSlabSamples s).μ A)) := by
  change Tendsto _ _ (𝓝 (Measure.sum (fun n => (slabAtoms (s n)).μ) A))
  rw [Measure.sum_apply _ hm]
  exact (CompleteLattice.summable.hasSum.tendsto_sum_nat (f := fun n => (slabAtoms (s n)).μ A)).comp
    (tendsto_add_atTop_nat 1)

private theorem tendsto_boxIntensity_slab_prefix {d : ℕ} {A : Set (BoxE d)}
    (hm : MeasurableSet A) (hfin : boxIntensity d A < ⊤) :
    Tendsto (fun N : ℕ => (boxIntensity d).real
      (A ∩ ((univ : Set (Cube d)) ×ˢ Ioi ((-(N : ℝ) : ℝ) : WithTop ℝ))))
      atTop (𝓝 ((boxIntensity d).real A)) := by
  have he (N : ℕ) :
      boxIntensity d (A ∩ ((univ : Set (Cube d)) ×ˢ Ioi ((-(N : ℝ) : ℝ) : WithTop ℝ))) =
        ∑ n ∈ Finset.range (N+1), boxIntensity d (A ∩ poissonSlab d n) := by
    rw [← biUnion_poissonSlab_range, inter_iUnion]
    simp_rw [inter_iUnion]
    exact measure_biUnion_finset
      (fun i _ j _ hij => (poissonSlab_disjoint d hij).mono inter_subset_right inter_subset_right)
      (fun n _ => hm.inter (measurableSet_poissonSlab d n))
  simp_rw [Measure.real, he]
  apply (ENNReal.tendsto_toReal hfin.ne).comp
  have hsum : (∑' n, boxIntensity d (A ∩ poissonSlab d n)) = boxIntensity d A := by
    rw [← measure_iUnion
      (fun i j hij => (poissonSlab_disjoint d hij).mono inter_subset_right inter_subset_right)
      (fun n => hm.inter (measurableSet_poissonSlab d n)), ← inter_iUnion, iUnion_poissonSlab,
      inter_univ]
  rw [← hsum]
  exact (CompleteLattice.summable.hasSum.tendsto_sum_nat (f := fun n => boxIntensity d (A ∩ poissonSlab d n))).comp
    (tendsto_add_atTop_nat 1)

/-- On disjoint finite-intensity sets, the transformed counts have the
mixed moments prescribed by the product of Poisson laws. -/
theorem boxPoissonLaw_count_moments {d : ℕ} {J : Type*} [Fintype J]
    (A : J → Set (BoxE d)) (m : J → ℕ) (hm : ∀ j, MeasurableSet (A j))
    (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hfin : ∀ j, boxIntensity d (A j) < ⊤) :
    (∫ ν, ∏ j, countExp (ν.μ (A j)) ^ m j ∂(boxPoissonLaw d).toMeasure) =
      Real.exp (-(∑ j, (boxIntensity d).real (A j) * (1-Real.exp (-(m j : ℝ))))) := by
  let μ := Measure.infinitePi fun n => (slabSampleLaw d n).toMeasure
  let w (j : J) := (m j : ℝ)
  let F (N : ℕ) (s : SlabSamples d) := Real.exp (-(∑ n ∈ Finset.range (N+1),
    ∑ j, w j * (slabAtoms (s n)).μ.real (A j)))
  have hmeas (N : ℕ) : AEStronglyMeasurable (F N) μ :=
    (Real.continuous_exp.measurable.comp (Finset.measurable_sum _ (fun n _ =>
      (slabAtoms_weighted_count_measurable A w hm).comp (measurable_pi_apply n))).neg).aestronglyMeasurable
  have hpt (s : SlabSamples d) :
      Tendsto (fun N => F N s) atTop
        (𝓝 (∏ j, countExp ((assembleSlabSamples s).μ (A j)) ^ m j)) := by
    have hrepr (N : ℕ) : F N s =
        ∏ j, countExp (∑ n ∈ Finset.range (N+1), (slabAtoms (s n)).μ (A j)) ^ m j := by
      unfold F
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib, Real.exp_sum]
      apply Finset.prod_congr rfl
      intro j _
      rw [countExp_of_ne_top (ENNReal.sum_lt_top.mpr (fun n _ => slabAtoms_measure_lt_top (s n) _)).ne,
        ENNReal.toReal_sum (fun n _ => (slabAtoms_measure_lt_top (s n) _).ne),
        ← Real.exp_natCast_mul, ← Finset.mul_sum]
      congr 1
      unfold w Measure.real
      ring
    simp_rw [hrepr]
    exact tendsto_finsetProd _ fun j _ =>
      ((continuous_countExp.tendsto _).comp (tendsto_slab_prefix_count s (hm j))).pow (m j)
  have hbound (N : ℕ) : ∀ᵐ s ∂μ, ‖F N s‖ ≤ 1 := Eventually.of_forall fun s => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun n _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg))
  have hlim := tendsto_integral_of_dominated_convergence (fun _ : SlabSamples d => (1 : ℝ))
    hmeas (integrable_const 1) hbound (Eventually.of_forall hpt)
  have hprefix (N : ℕ) := slabSamples_prefix_count_laplace N A w hm hd (fun j => Nat.cast_nonneg (m j))
  have hlim' : Tendsto (fun N => ∫ s, F N s ∂μ) atTop
      (𝓝 (Real.exp (-(∑ j, (boxIntensity d).real (A j) * (1-Real.exp (-w j)))))) := by
    simp_rw [show ∀ N : ℕ, (∫ s, F N s ∂μ) = _ from hprefix]
    exact (Real.continuous_exp.tendsto _).comp ((tendsto_finsetSum _ fun j _ =>
      (tendsto_boxIntensity_slab_prefix (hm j) (hfin j)).mul_const (1-Real.exp (-w j))).neg)
  rw [boxPoissonLaw, ProbabilityMeasure.toMeasure_map,
    integral_map assembleSlabSamples_measurable.aemeasurable]
  · exact tendsto_nhds_unique hlim hlim'
  · exact (Finset.measurable_prod _ fun j _ =>
      (continuous_countExp.measurable.comp (measurable_height_counts (A j) (hm j))).pow_const
        (m j)).aestronglyMeasurable

end ZeroAverageGFF
