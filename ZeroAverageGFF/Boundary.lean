module

public import ZeroAverageGFF.GaussianTail
public import ZeroAverageGFF.BoundaryGeometry

/-! # The boundary terms in Lemma 4.1 -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Finset
open scoped Topology

namespace ZeroAverageGFF
variable {d : ℕ} {n : ℕ+}

/-- The union bound pays a factor of at most n^(1/8) over the independent
one-site scale, leaving a net n^(-1/8) from the boundary. -/
theorem boundary_error_le (hd : 3 ≤ d) (n : ℕ+) :
    ((boundarySites d n).card : ℝ) * siteBound d n ≤
      (4 * d) * ((n : ℕ) : ℝ)^(-(1/8) : ℝ) := by
  let r := ((n : ℕ) : ℝ)
  have hr : 0 < r := zero_lt_one.trans_le (side_one_le n)
  unfold siteBound
  apply (mul_le_mul_of_nonneg_right (boundary_card d n) (by positivity :
    0 ≤ r ^ (1/8 : ℝ) / r ^ d)).trans_eq
  have he : r ^ (3/4 : ℝ) * r ^ (1/8 : ℝ) = r ^ (-(1/8) : ℝ) * r := by
    rw [← Real.rpow_add hr, ← Real.rpow_add_one hr.ne']
    norm_num
  have hd' : r ^ (d - 1) * r = r^d := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ d by omega)]
  calc
    _ = 4 * d * (r ^ (3/4 : ℝ) * r ^ (1/8 : ℝ)) * r ^ (d - 1) / r^d := by
      dsimp only [r]; ring
    _ = _ := by
      rw [he, ← hd']
      change _ = 4 * d * r ^ (-(1/8) : ℝ)
      field_simp

theorem boundary_failure_le {Ω S : Type} {B : ℝ} [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω)
    (X : Ω → S → ℝ) (hX : Measurable X) (g : Torus d n → S) (δ : ℝ)
    (ha : 0 < scale d n) (hsite : ∀ x : Torus d n,
      prob (Q.map X) {ω | threshold d n δ ≤ ω (g x)} ≤ B) :
    prob Q {ω | ∀ x : Torus d n, ¬ interior x → mark d n (X ω (g x)) ≤ δ}ᶜ ≤
      ((boundarySites d n).card : ℝ) * B := by
  let A := fun x => {ω | threshold d n δ ≤ X ω (g x)}
  have hA (x : Torus d n) : Q.toMeasure.real (A x) ≤ B := by
    have h := hsite x
    have hm : MeasurableSet {ω : S → ℝ | threshold d n δ ≤ ω (g x)} :=
      measurableSet_le measurable_const (measurable_pi_apply (g x))
    rw [prob, measureReal_def, ProbabilityMeasure.toMeasure_map, Measure.map_apply hX hm] at h
    exact h
  apply le_trans _ (le_trans (measureReal_biUnion_finset_le (μ := Q.toMeasure) (boundarySites d n) A)
    (le_trans (sum_le_sum (fun i _ => hA i)) (by simp)))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  obtain ⟨x, hx⟩ := not_forall.mp (show ¬ ∀ x : Torus d n,
    ¬ interior x → mark d n (X ω (g x)) ≤ δ from hω)
  obtain ⟨hi, hδ⟩ := not_imp.mp hx
  refine Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨(mem_boundarySites x).mpr hi, ?_⟩⟩
  rw [mark, not_le, lt_div_iff₀ ha, lt_sub_iff_add_lt, mul_comm δ] at hδ
  exact hδ.le

theorem boundaryEstimate : BoundaryEstimate := by
  intro hvar d hd P L Q hP hL hQ δ
  have hzero := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/8 by norm_num)).comp tendsto_side
  have h := hzero.const_mul (4 * (d : ℝ))
  rw [mul_zero] at h
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    · exact Eventually.of_forall fun _ => measureReal_nonneg
    filter_upwards [eventuallyPositiveScale d hd, site_tail hd δ,
      (hvar d hd δ).eventually (eventually_lt_nhds zero_lt_one)] with n ha hsite hv
    apply le_trans _ (boundary_error_le hd n)
    apply boundary_failure_le (Q n) Prod.fst measurable_fst id δ ha
    intro x
    rw [(hQ n).1]
    apply hsite (hP n) x
    rw [torusGreen_self]
    exact hv.le
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    · exact Eventually.of_forall fun _ => measureReal_nonneg
    filter_upwards [eventuallyPositiveScale d hd, site_tail hd δ] with n ha hsite
    apply le_trans _ (boundary_error_le hd n)
    apply boundary_failure_le (Q n) Prod.snd measurable_snd liftSite δ ha
    intro x
    rw [(hQ n).2]
    apply hsite hL (liftSite x)
    simp

theorem lemma_4_1_of_variance (rate : VarianceAtThreshold) : Lemma41 :=
  lemma41_of_estimates rate boundaryEstimate interiorEstimate

theorem lemma_4_1_of_diagonal (diag : DiagonalRate) : Lemma41 :=
  lemma_4_1_of_variance (varianceAtThreshold_of_diagonalRate diag)

end ZeroAverageGFF
