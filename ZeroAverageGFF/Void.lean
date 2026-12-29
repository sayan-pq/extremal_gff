module
public import ZeroAverageGFF.Maxima
public import ZeroAverageGFF.Projection
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal CompactlySupported
namespace ZeroAverageGFF
variable {d : ℕ}

/-! # Continuity of void probabilities
A continuous cutoff of the height gives a bounded continuous function of the
point measure between the two void indicators at nearby levels.
-/

theorem PointMeasure.continuous_eval {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    (f : C_c(X, ℝ)) : Continuous (fun μ : PointMeasure X => μ.eval f) := by
  have h : Continuous (fun μ : PointMeasure X => μ.eval) := continuous_induced_dom
  exact (continuous_apply f).comp h

theorem PointMeasure.has_atom_of_ne_zero {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    (μ : PointMeasure X) {A : Set X} (hA : MeasurableSet A) (h : μ.μ A ≠ 0) :
    ∃ x ∈ A, Measure.dirac x ≤ μ.μ := by
  obtain ⟨ι, hc, x, hx⟩ := μ.counting
  rw [hx, Measure.sum_apply_of_countable, Ne, tsum_eq_zero_iff] at h
  obtain ⟨i, hi⟩ := not_forall.mp h
  refine ⟨x i, by_contra fun hn => hi ((dirac_eq_zero_iff_notMem hA).2 hn), ?_⟩
  rw [hx]
  exact Measure.le_sum (fun j => Measure.dirac (x j)) i

theorem void_cutoff (d : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ F : BoundedContinuousFunction (PointMeasure (E d)) ℝ,
      (noExceedance d a).indicator 1 ≤ ⇑F ∧ ⇑F ≤ (noExceedance d b).indicator 1 := by
  let K (r : ℝ) := (univ : Set (Space d)) ×ˢ Ici (r : WithTop ℝ)
  have compact (r : ℝ) : IsCompact (K r) := by
    unfold K
    rw [← Icc_top]
    exact isCompact_univ.prod isCompact_Icc
  have hclosed : IsClosed (upperTail d a)ᶜ :=
    (isOpen_univ.prod isOpen_Ioi).isClosed_compl
  have hdisj : Disjoint (upperTail d a)ᶜ (K b) := by
    exact disjoint_left.mpr fun x hx hx' => hx ⟨mem_univ _, (WithTop.coe_lt_coe.mpr hab).trans_le hx'.2⟩
  obtain ⟨f, hf0, hf1, hf⟩ := exists_continuous_zero_one_of_isClosed hclosed
    (compact b).isClosed hdisj
  have hs : Function.support f ⊆ upperTail d a :=
    fun x hx => by_contra fun hn => hx (hf0 hn)
  have hcf : HasCompactSupport ⇑f :=
    HasCompactSupport.of_support_subset_isCompact (compact a)
      (fun x hx => ⟨mem_univ _, mem_Ici.mpr (mem_Ioi.mp (hs hx).2).le⟩)
  let g : C_c(E d, ℝ) := ⟨f, hcf⟩
  let F : C(PointMeasure (E d), ℝ) :=
    ⟨fun μ => max 0 (1 - μ.eval g), continuous_const.max (continuous_const.sub
      (PointMeasure.continuous_eval g))⟩
  have hF (μ : PointMeasure (E d)) : F μ ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (integral_nonneg fun x => (hf x).1))⟩
  have hbound (μ ν) : dist (F μ) (F ν) ≤ 1 := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(hF μ).1, (hF μ).2, (hF ν).1, (hF ν).2]
  refine ⟨BoundedContinuousFunction.mkOfBound F 1 hbound, ?_, ?_⟩
  · intro μ
    change (noExceedance d a).indicator 1 μ ≤ F μ
    by_cases h : μ ∈ noExceedance d a
    · rw [indicator_of_mem h]
      have hz : μ.eval g = 0 :=
        integral_eq_zero_of_ae (ae_iff.mpr (measure_mono_null hs h))
      change (1 : ℝ) ≤ max 0 (1 - μ.eval g)
      simp [hz]
    · rw [indicator_of_notMem h]
      exact (hF μ).1
  · intro μ
    change F μ ≤ (noExceedance d b).indicator 1 μ
    by_cases h : μ ∈ noExceedance d b
    · rw [indicator_of_mem h]
      exact (hF μ).2
    rw [indicator_of_notMem h]
    obtain ⟨x, hx, hxμ⟩ := μ.has_atom_of_ne_zero (measurableSet_upperTail d b) h
    have : IsLocallyFiniteMeasure μ.μ := μ.locallyFinite
    have hle := integral_mono_measure hxμ (ae_of_all μ.μ fun y => (hf y).1)
      (f.continuous.integrable_of_hasCompactSupport hcf)
    rw [integral_dirac, hf1 (show x ∈ K b from ⟨mem_univ _, mem_Ici.mpr (mem_Ioi.mp hx.2).le⟩)] at hle
    exact max_le le_rfl (sub_nonpos.mpr hle)


theorem isClosed_noExceedance (d : ℕ) (z : ℝ) : IsClosed (noExceedance d z) := by
  apply isClosed_of_closure_subset
  intro μ hμ
  by_contra hn
  obtain ⟨x, hx, hxμ⟩ := μ.has_atom_of_ne_zero (measurableSet_upperTail d z) hn
  obtain ⟨w, hw, hxw⟩ := exists_between (show (z : WithTop ℝ) < x.2 from hx.2)
  obtain ⟨b, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hxw)
  obtain ⟨F, h₁, h₂⟩ := void_cutoff d (WithTop.coe_lt_coe.mp hw)
  have hb : μ ∉ noExceedance d b := by
    intro h
    have hp := hxμ (upperTail d b)
    rw [Measure.dirac_apply_of_mem (show x ∈ upperTail d b from ⟨mem_univ _, hxw⟩),
        show μ.μ (upperTail d b) = 0 from h] at hp
    exact one_ne_zero (le_antisymm hp zero_le)
  have incl : noExceedance d z ⊆ {ν | 1 ≤ F ν} := by
    intro ν hν
    change 1 ≤ F ν
    simpa only [indicator_of_mem hν, Pi.one_apply] using h₁ ν
  have hle : 1 ≤ F μ := closure_minimal incl (isClosed_le continuous_const F.continuous) hμ
  have hge := h₂ μ
  rw [indicator_of_notMem hb] at hge
  exact one_pos.not_ge (hle.trans hge)

theorem void_integral_bounds (d : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ F : BoundedContinuousFunction (PointMeasure (E d)) ℝ,
      ∀ P : ProbabilityMeasure (PointMeasure (E d)),
        prob P (noExceedance d a) ≤ (∫ μ, F μ ∂P.toMeasure) ∧
        (∫ μ, F μ ∂P.toMeasure) ≤ prob P (noExceedance d b) := by
  obtain ⟨F, hlo, hhi⟩ := void_cutoff d hab
  refine ⟨F, fun P => ?_⟩
  have ha := (isClosed_noExceedance d a).measurableSet
  have hb := (isClosed_noExceedance d b).measurableSet
  unfold prob
  rw [← integral_indicator_one ha, ← integral_indicator_one hb]
  exact ⟨integral_mono ((integrable_const _).indicator ha) (F.integrable _) hlo,
    integral_mono (F.integrable _) ((integrable_const _).indicator hb) hhi⟩

/-- Weak convergence to the specified Poisson law entails convergence of void probabilities. -/
theorem voidContinuity : VoidContinuity := by
  intro d z
  refine ⟨(isClosed_noExceedance d z).measurableSet, ?_⟩
  intro P η hη hlim
  have hc : Continuous (fun w => prob η (noExceedance d w)) := by
    simp_rw [poisson_noExceedance hη]
    exact (continuous_id.neg.rexp.neg.rexp)
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro x hx
    have hleft : ∀ᶠ a in 𝓝[<] z, x < prob η (noExceedance d a) :=
      (hc.continuousWithinAt.tendsto).eventually (eventually_gt_nhds hx)
    obtain ⟨a, ha, hxa⟩ := (Eventually.and (eventually_mem_set.mpr self_mem_nhdsWithin) hleft).exists
    obtain ⟨F, hF⟩ := void_integral_bounds d (show a < z from ha)
    filter_upwards [(h F).eventually (eventually_gt_nhds (hxa.trans_le (hF η).1))] with n hn
    exact hn.trans_le (hF (P n)).2
  · intro y hy
    have hright : ∀ᶠ b in 𝓝[>] z, prob η (noExceedance d b) < y :=
      (hc.continuousWithinAt.tendsto).eventually (eventually_lt_nhds hy)
    obtain ⟨b, hb, hby⟩ := (Eventually.and (eventually_mem_set.mpr self_mem_nhdsWithin) hright).exists
    obtain ⟨F, hF⟩ := void_integral_bounds d (show z < b from hb)
    filter_upwards [(h F).eventually (eventually_lt_nhds ((hF η).2.trans_lt hby))] with n hn
    exact (hF (P n)).1.trans_lt hn

end ZeroAverageGFF
