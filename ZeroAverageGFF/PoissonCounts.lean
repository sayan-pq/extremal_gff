module
public import ZeroAverageGFF.PoissonSlabLaplace

/-! # Count transforms for finite samples in a Poisson slab -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace ZeroAverageGFF

/-- Pointwise cost for a finite family of weighted counting tests. -/
def countCost {X J : Type*} [Fintype J] (A : J → Set X) (w : J → ℝ) (x : X) : ℝ :=
  ∑ j, (A j).indicator (fun _ => w j) x

theorem countCost_nonneg {X J : Type*} [Fintype J] (A : J → Set X)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (x : X) : 0 ≤ countCost A w x :=
  Finset.sum_nonneg fun j _ => indicator_nonneg (fun _ _ => hw j) _

theorem countCost_measurable {X J : Type*} [Fintype J] [MeasurableSpace X]
    (A : J → Set X) (w : J → ℝ) (hm : ∀ j, MeasurableSet (A j)) :
    Measurable (countCost A w) :=
  Finset.measurable_sum _ fun j _ => measurable_const.indicator (hm j)

theorem countCost_of_mem {X J : Type*} [Fintype J] {A : J → Set X}
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) (w : J → ℝ)
    {j : J} {x : X} (hx : x ∈ A j) : countCost A w x = w j := by
  classical
  unfold countCost
  rw [Finset.sum_eq_single j]
  · exact indicator_of_mem hx _
  · intro i _ hij
    exact indicator_of_notMem (fun hi => Set.disjoint_left.mp (hd hij) hi hx) _
  · simp

theorem countCost_of_notMem {X J : Type*} [Fintype J] (A : J → Set X)
    (w : J → ℝ) {x : X} (hx : x ∉ ⋃ j, A j) : countCost A w x = 0 :=
  Finset.sum_eq_zero fun j _ => indicator_of_notMem (fun h => hx (mem_iUnion.mpr ⟨j,h⟩)) _

/-- The weighted count of a finite sample is the sum of the costs of its atoms. -/
theorem slabAtoms_weighted_count {d n : ℕ} {J : Type*} [Fintype J]
    (s : SlabSample d n) (A : J → Set (BoxE d)) (w : J → ℝ)
    (hm : ∀ j, MeasurableSet (A j)) :
    (∑ j, w j * (slabAtoms s).μ.real (A j)) = ∑ i : Fin s.1, countCost A w (s.2 i) := by
  classical
  have he (j : J) : (slabAtoms s).μ.real (A j) =
      ∑ i : Fin s.1, (A j).indicator (fun _ : BoxE d => (1 : ℝ)) (s.2 i) := by
    change ((∑ i : Fin s.1, Measure.dirac (s.2 i : BoxE d)) (A j)).toReal = _
    rw [← Measure.sum_fintype, Measure.sum_apply _ (hm j), tsum_fintype, ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [Measure.dirac_apply' _ (hm j)]
      by_cases hi : (s.2 i : BoxE d) ∈ A j <;> simp [hi]
    · exact fun i _ => measure_ne_top _ _
  simp_rw [he, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  unfold countCost
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : (s.2 i : BoxE d) ∈ A j <;> simp [h]

/-- The Laplace transform of weighted counts on disjoint sets in one slab. -/
theorem slabSample_count_laplace {d : ℕ} (n : ℕ) {J : Type*} [Fintype J]
    (A : J → Set (BoxE d)) (w : J → ℝ) (hm : ∀ j, MeasurableSet (A j))
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) (hw : ∀ j, 0 ≤ w j) :
    (∫ s, Real.exp (-(∑ j, w j * (slabAtoms s).μ.real (A j))) ∂(slabSampleLaw d n).toMeasure) =
      Real.exp (-(∑ j, (boxIntensity d).real (A j ∩ poissonSlab d n) *
        (1-Real.exp (-w j)))) := by
  classical
  let Λ := slabIntensity d n
  let b (x : poissonSlab d n) := countCost A w x
  let a (x : poissonSlab d n) := Real.exp (-b x)
  let u (s : SlabSample d n) := ∑ i : Fin s.1, b (s.2 i)
  have hb : Measurable b := (countCost_measurable A w hm).comp measurable_subtypeVal
  have hu : Measurable u := by
    rw [measurable_iff_comap_le]
    apply le_iInf
    intro k
    apply MeasurableSpace.comap_le_iff_le_map.mpr
    rw [MeasurableSpace.map_comp]
    apply Measurable.le_map
    change Measurable (fun x : Fin k → poissonSlab d n => ∑ i, b (x i))
    exact Finset.measurable_sum _ fun i _ => hb.comp (measurable_pi_apply i)
  have hu₀ s : 0 ≤ u s := Finset.sum_nonneg fun i _ => countCost_nonneg A w hw (s.2 i)
  simp_rw [slabAtoms_weighted_count _ A w hm]
  change (∫ s, Real.exp (-u s) ∂(slabSampleLaw d n).toMeasure) = _
  rw [slabSampleLaw_integral_of_product d n (fun s => Real.exp (-u s)) (Real.continuous_exp.measurable.comp hu.neg)
    (integrable_exp_neg_of_nonneg hu hu₀) a (fun k x => by
      change Real.exp (-(∑ i : Fin k, b (x i))) = ∏ i, Real.exp (-b (x i))
      rw [← Finset.sum_neg_distrib, Real.exp_sum])]
  let B (j : J) : Set (poissonSlab d n) := Subtype.val ⁻¹' A j
  have hmB j : MeasurableSet (B j) := measurable_subtypeVal (hm j)
  have ha : Integrable a Λ.normalize.toMeasure :=
    integrable_exp_neg_of_nonneg hb (fun x => countCost_nonneg A w hw x)
  have hi : Integrable (fun x => 1-a x) Λ.toMeasure := by
    exact (integrable_const (1 : ℝ)).sub (integrable_exp_neg_of_nonneg hb
      (fun x => countCost_nonneg A w hw x))
  have hz (x : poissonSlab d n) (hx : x ∉ ⋃ j ∈ (Finset.univ : Finset J), B j) :
      1-a x = 0 := by
    have h : (x : BoxE d) ∉ ⋃ j, A j := by
      intro hx'
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx'
      exact hx (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_univ _,hj⟩⟩)
    simp [a,b,countCost_of_notMem A w h]
  have herr := integral_partition_error Λ.toMeasure Finset.univ B
    (fun j => 1-Real.exp (-w j)) (fun j _ => hmB j)
    (fun i _ j _ hij => (hd hij).preimage _) (measure_ne_top _ _) hi hz
    (ε := 0) (fun j _ x hx => by simp [a,b,countCost_of_mem hd w (show (x : BoxE d) ∈ A j from hx)])
  have heq : (∫ x, (1-a x) ∂Λ.toMeasure) = ∑ j, (1-Real.exp (-w j))*Λ.toMeasure.real (B j) :=
    by
      rw [zero_mul, abs_le] at herr
      linarith only [herr.1,herr.2]
  have hB (j : J) : Λ.toMeasure.real (B j) = (boxIntensity d).real (A j ∩ poissonSlab d n) := by
    simp only [Measure.real]
    rw [← Measure.restrict_apply (hm j), ← slabIntensity_map,
      Measure.map_apply measurable_subtypeVal (hm j)]
  simp_rw [hB, mul_comm (1-Real.exp (-w _))] at heq
  rw [← heq]
  have he : Λ.toMeasure = (Λ.mass : ℝ≥0∞) • Λ.normalize.toMeasure :=
    congrArg (fun M : FiniteMeasure (poissonSlab d n) => M.toMeasure) Λ.self_eq_mass_smul_normalize
  change Real.exp ((Λ.mass : ℝ)*((∫ x, a x ∂Λ.normalize.toMeasure)-1)) =
    Real.exp (-(∫ x, (1-a x) ∂Λ.toMeasure))
  rw [he, integral_smul_measure, smul_eq_mul, ENNReal.coe_toReal,
    integral_sub (integrable_const _) ha, integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  congr 1
  ring

theorem slabAtoms_weighted_count_measurable {d n : ℕ} {J : Type*} [Fintype J]
    (A : J → Set (BoxE d)) (w : J → ℝ) (hm : ∀ j, MeasurableSet (A j)) :
    Measurable (fun s : SlabSample d n => ∑ j, w j * (slabAtoms s).μ.real (A j)) := by
  simp_rw [slabAtoms_weighted_count _ A w hm]
  rw [measurable_iff_comap_le]
  apply le_iInf
  intro k
  apply MeasurableSpace.comap_le_iff_le_map.mpr
  rw [MeasurableSpace.map_comp]
  apply Measurable.le_map
  change Measurable (fun x : Fin k → poissonSlab d n => ∑ i, countCost A w (x i))
  exact Finset.measurable_sum _ fun i _ =>
    ((countCost_measurable A w hm).comp measurable_subtypeVal).comp (measurable_pi_apply i)

/-- The joint count transform on the first finitely many slabs has the
Poisson exponent for their combined intensity. -/
theorem slabSamples_prefix_count_laplace {d : ℕ} (N : ℕ) {J : Type*} [Fintype J]
    (A : J → Set (BoxE d)) (w : J → ℝ) (hm : ∀ j, MeasurableSet (A j))
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) (hw : ∀ j, 0 ≤ w j) :
    (∫ s : SlabSamples d, Real.exp (-(∑ n ∈ Finset.range (N+1),
       ∑ j, w j * (slabAtoms (s n)).μ.real (A j)))
       ∂Measure.infinitePi (fun n => (slabSampleLaw d n).toMeasure)) =
      Real.exp (-(∑ j, (boxIntensity d).real
        (A j ∩ ((univ : Set (Cube d)) ×ˢ Ioi ((-(N : ℝ) : ℝ) : WithTop ℝ))) *
        (1-Real.exp (-w j)))) := by
  let g (n : ℕ) (s : SlabSample d n) :=
    Real.exp (-(∑ j, w j * (slabAtoms s).μ.real (A j)))
  have hg (n : ℕ) : Measurable (g n) :=
    Real.continuous_exp.measurable.comp (slabAtoms_weighted_count_measurable (n := n) A w hm).neg
  have he (s : SlabSamples d) :
      Real.exp (-(∑ n ∈ Finset.range (N+1),
        ∑ j, w j * (slabAtoms (s n)).μ.real (A j))) =
      ∏ n ∈ Finset.range (N+1), g n (s n) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
  simp_rw [he]
  rw [integral_slabSamples_prod N g hg]
  dsimp only [g]
  simp_rw [slabSample_count_laplace _ A w hm hd hw]
  rw [← Real.exp_sum, Finset.sum_neg_distrib, Finset.sum_comm]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, ← biUnion_poissonSlab_range, inter_iUnion]
  simp_rw [inter_iUnion]
  congr 1
  exact (measureReal_biUnion_finset
    (fun i _ k _ hik => (poissonSlab_disjoint d hik).mono inter_subset_right inter_subset_right)
    (fun i _ => (hm j).inter (measurableSet_poissonSlab d i))
    (fun i _ => ne_top_of_le_ne_top (boxIntensity_poissonSlab_lt_top d i).ne
      (measure_mono inter_subset_right))).symm

end ZeroAverageGFF
