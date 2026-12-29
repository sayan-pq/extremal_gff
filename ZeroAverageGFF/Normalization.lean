module

public import ZeroAverageGFF.Void
public import ZeroAverageGFF.Transience

/-! # The Gaussian normalization and the maximum of the field -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology

namespace ZeroAverageGFF

theorem tendsto_side : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp (f := fun n : ℕ+ => (n : ℕ))
  refine tendsto_atTop.mpr fun m => ?_
  filter_upwards [eventually_ge_atTop (⟨m + 1, Nat.succ_pos _⟩ : ℕ+)] with n hn
  exact le_trans (Nat.le_succ m) hn

theorem tendsto_log_size {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun n : ℕ+ => Real.log (((n : ℕ) : ℝ)^d)) atTop atTop :=
  Real.tendsto_log_atTop.comp ((tendsto_pow_atTop (show d ≠ 0 by omega)).comp tendsto_side)

theorem centering_bounds {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ n : ℕ+ in atTop,
      let s := Real.sqrt (variance d) * Real.sqrt (2 * Real.log (((n : ℕ) : ℝ)^d))
      0 < s ∧ s / 2 ≤ centering d n ∧ centering d n ≤ s := by
  filter_upwards [(tendsto_log_size hd).eventually (eventually_ge_atTop 1),
    (tendsto_log_size hd).eventually (eventually_ge_atTop (Real.log (4 * Real.pi)))] with n hn hp
  let L := Real.log (((n : ℕ) : ℝ)^d)
  change 1 ≤ L at hn
  change Real.log (4 * Real.pi) ≤ L at hp
  have hL : 0 < L := by linarith
  have hroot : 0 < Real.sqrt (2 * L) := by positivity
  have hv := variance_pos hd
  have hpos : 0 < Real.sqrt (variance d) := Real.sqrt_pos.2 hv
  have hlarge : (Real.log L + Real.log (4 * Real.pi)) / (2 * Real.sqrt (2 * L)) ≤
      Real.sqrt (2 * L) / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (show 0 ≤ 2 * L by positivity), Real.log_le_sub_one_of_pos hL]
  have hsmall : 0 ≤ (Real.log L + Real.log (4 * Real.pi)) / (2 * Real.sqrt (2 * L)) :=
    div_nonneg (add_nonneg (Real.log_nonneg hn)
      (Real.log_nonneg (by linarith [Real.two_le_pi]))) (by positivity)
  refine ⟨mul_pos hpos hroot, ?_, ?_⟩
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hpos.le
  · exact mul_le_mul_of_nonneg_left (sub_le_self _ hsmall) hpos.le

theorem centering_pos {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ n in atTop, 0 < centering d n := by
  filter_upwards [centering_bounds hd] with n hn
  exact lt_of_lt_of_le (half_pos hn.1) hn.2.1

theorem eventuallyPositiveScale : EventuallyPositiveScale := by
  intro d hd
  filter_upwards [centering_pos hd] with n hn
  exact div_pos (variance_pos hd) hn

/-- Corollary 2.3 follows from Theorem 2.2 alone. -/
theorem gumbel_of_poisson (h : Theorem22) : Corollary23 :=
  corollary23_of_theorem22 h eventuallyPositiveScale voidContinuity

end ZeroAverageGFF
