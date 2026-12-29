module
public import ZeroAverageGFF.ProjectPoisson
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Measurability of point counts in the vague topology -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal CompactlySupported

namespace ZeroAverageGFF

theorem PointMeasure.isOpen_count_gt {X : Type} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [RegularSpace X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} (hU : IsOpen U) (r : ℝ≥0∞) :
    IsOpen {ν : PointMeasure X | r < ν.μ U} := by
  classical
  apply isOpen_iff_forall_mem_open.mpr
  intro ν hν
  obtain ⟨ι, _, x, hx⟩ := ν.counting
  change r < ν.μ U at hν
  rw [hx, Measure.sum_apply_of_countable, tsum_eq_iSup_sum, lt_iSup_iff] at hν
  obtain ⟨s, hs⟩ := hν
  let t := s.filter fun i => x i ∈ U
  have hcard : r < (t.card : ℝ≥0∞) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    simpa only [Measure.dirac_apply' _ hU.measurableSet, Set.indicator, Pi.one_apply,
      Nat.cast_one] using hs
  let K := x '' (t : Set ι)
  have hc : IsCompact K := (t.finite_toSet.image x).isCompact
  have hKU : K ⊆ U := by
    rintro _ ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.mp hi).2
  obtain ⟨f, hf1, hf0, hfcomp, hf⟩ := exists_continuous_one_zero_of_isCompact
    hc hU.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKU)
  let g : C_c(X, ℝ) := ⟨f, hfcomp⟩
  let W := {μ : PointMeasure X | r < ENNReal.ofReal (μ.eval g)}
  have hW : IsOpen W :=
    isOpen_lt continuous_const (ENNReal.continuous_ofReal.comp (PointMeasure.continuous_eval g))
  refine ⟨W, ?_, hW, ?_⟩
  · intro μ hμ
    have : IsLocallyFiniteMeasure μ.μ := μ.locallyFinite
    have hi := f.continuous.integrable_of_hasCompactSupport (μ := μ.μ) hfcomp
    change r < ENNReal.ofReal (∫ y, f y ∂μ.μ) at hμ
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => (hf y).1)] at hμ
    apply hμ.trans_le
    rw [← lintegral_indicator_one hU.measurableSet]
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy, Pi.one_apply, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hf y).2
    · have hz : f y = 0 := hf0 hy
      simp [hz, indicator_of_notMem hy]
  · have : IsLocallyFiniteMeasure ν.μ := ν.locallyFinite
    have hle : (∑ i ∈ t, Measure.dirac (x i)) ≤ ν.μ := by
      rw [hx]
      intro A
      rw [Measure.sum_apply_of_countable, sum_apply]
      exact sum_le_tsum _
    have hi := f.continuous.integrable_of_hasCompactSupport (μ := ν.μ) hfcomp
    have h := integral_mono_measure hle (ae_of_all _ fun y => (hf y).1) hi
    rw [integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))] at h
    simp_rw [integral_dirac] at h
    have hsum : (∑ i ∈ t, f (x i)) = t.card := by
      rw [Finset.sum_congr rfl (fun i hi => hf1 (show x i ∈ K from mem_image_of_mem x hi))]
      simp
    rw [hsum] at h
    change r < ENNReal.ofReal (∫ y, f y ∂ν.μ)
    exact hcard.trans_le (by simpa using ENNReal.ofReal_le_ofReal h)

end ZeroAverageGFF

namespace ZeroAverageGFF

theorem measurable_open_count {X : Type} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [RegularSpace X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} (hU : IsOpen U) : Measurable (fun ν : PointMeasure X => ν.μ U) :=
  (lowerSemicontinuous_iff_isOpen_preimage.mpr (PointMeasure.isOpen_count_gt hU)).measurable

instance : WeaklyLocallyCompactSpace (WithTop ℝ) where
  exists_compact_mem_nhds z := by
    obtain ⟨a, ha⟩ := exists_lt z
    refine ⟨Ici a, ?_, Ici_mem_nhds ha⟩
    rw [← Icc_top]
    exact isCompact_Icc

theorem measurable_height_counts {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : Set (X × WithTop ℝ)) (hA : MeasurableSet A) :
    Measurable (fun ν : PointMeasure (X × WithTop ℝ) => ν.μ A) := by
  let U (n : ℕ) := (univ : Set X) ×ˢ Ioi ((-(n : ℝ)) : WithTop ℝ)
  have ho (n) : IsOpen (U n) := isOpen_univ.prod isOpen_Ioi
  have hU : (⋃ n, U n) = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨a, ha⟩ := exists_lt p.2
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt ha)
    obtain ⟨n, hn⟩ := exists_nat_gt (-z)
    exact mem_iUnion.mpr ⟨n, mem_univ _, (WithTop.coe_lt_coe.mpr (by linarith)).trans_le
      ((hz ▸ ha).le)⟩
  have hmono : Monotone U := fun i j hij p hp =>
    ⟨mem_univ _, mem_Ioi.mpr ((WithTop.coe_le_coe.mpr (neg_le_neg (Nat.cast_le.mpr hij))).trans_lt (mem_Ioi.mp hp.2))⟩
  let R (n : ℕ) (ν : PointMeasure (X × WithTop ℝ)) := ν.μ.restrict (U n)
  have hfin (n) (ν : PointMeasure (X × WithTop ℝ)) : IsFiniteMeasure (R n ν) := by
    have : IsLocallyFiniteMeasure ν.μ := ν.locallyFinite
    constructor
    change (ν.μ.restrict (U n)) univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    apply lt_of_le_of_lt (measure_mono (s := U n) (t := univ ×ˢ Icc (↑(-(n : ℝ)) : WithTop ℝ) ⊤)
      (fun p hp => ⟨mem_univ _, mem_Icc.mpr ⟨(mem_Ioi.mp hp.2).le, le_top⟩⟩))
    exact (isCompact_univ.prod isCompact_Icc).measure_lt_top
  have hR (n) : Measurable (R n) := by
    have := hfin n
    apply Measurable.measure_of_isPiSystem BorelSpace.measurable_eq isPiSystem_isOpen
    · intro S hS
      rw [show (fun ν => R n ν S) = (fun ν : PointMeasure (X × WithTop ℝ) => ν.μ (S ∩ U n)) from
        funext fun ν => Measure.restrict_apply hS.measurableSet]
      exact measurable_open_count (hS.inter (ho n))
    · simp only [R, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact measurable_open_count (ho n)
  have he (ν : PointMeasure (X × WithTop ℝ)) : ν.μ A = ⨆ n, R n ν A := by
    simp only [R, Measure.restrict_apply hA]
    have hm : Monotone (fun n => A ∩ U n) := fun _ _ h => inter_subset_inter_right _ (hmono h)
    rw [← hm.measure_iUnion, ← inter_iUnion, hU, inter_univ]
  have hm (n) : Measurable (fun ν : PointMeasure (X × WithTop ℝ) => R n ν A) :=
    (Measure.measurable_coe hA).comp (hR n)
  rw [show (fun ν : PointMeasure (X × WithTop ℝ) => ν.μ A) = _ from funext he]
  exact Measurable.iSup hm

theorem measurable_torus_counts (d : ℕ) (A : Set (E d)) (hA : MeasurableSet A) :
    Measurable (fun ν : PointMeasure (E d) => ν.μ A) :=
  measurable_height_counts A hA

theorem projectPoisson : ProjectPoisson :=
  projectPoisson_of_measurable_counts measurable_torus_counts

/-- Theorem 2.2 reduced to the outstanding inputs in the paper's argument. -/
theorem theorem22_of_remaining_inputs (existsLaw : LatticeExistence) (lattice : Equation5)
    (coupling : Lemma28) (diagonal : DiagonalRate) (vague : VagueCriterion) : Theorem22 :=
  theorem22_of_paper_inputs existsLaw lattice coupling diagonal vague measurable_torus_counts

end ZeroAverageGFF
