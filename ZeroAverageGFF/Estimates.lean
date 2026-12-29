module
public import ZeroAverageGFF.Normalization
public import ZeroAverageGFF.Reductions
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace ZeroAverageGFF
variable {d : ℕ}

/-! # The scale of the variance error and the interior comparison in §4.1 -/

theorem centering_sq_bounds (hd : 3 ≤ d) :
    ∀ᶠ n : ℕ+ in atTop,
      let L := Real.log (((n : ℕ) : ℝ)^d)
      variance d * L / 2 ≤ centering d n ^ 2 ∧ centering d n ^ 2 ≤ 2 * variance d * L := by
  filter_upwards [centering_bounds hd, (tendsto_log_size hd).eventually
    (eventually_ge_atTop 0)] with n hn hL
  let L := Real.log (((n : ℕ) : ℝ)^d)
  let s := Real.sqrt (variance d) * Real.sqrt (2 * L)
  have hs : s ^ 2 = 2 * variance d * L := by
    unfold s
    rw [mul_pow, Real.sq_sqrt (variance_pos hd).le, Real.sq_sqrt (mul_nonneg zero_le_two hL)]
    ring
  have h₁ : 0 < s := hn.1
  have h₂ : s / 2 ≤ centering d n := hn.2.1
  have h₃ : centering d n ≤ s := hn.2.2
  exact ⟨le_trans (show variance d * L / 2 ≤ (s / 2)^2 by nlinarith)
      (pow_le_pow_left₀ (half_pos h₁).le h₂ 2),
    (pow_le_pow_left₀ ((half_pos h₁).le.trans h₂) h₃ 2).trans_eq hs⟩

theorem scale_sq_bounds (hd : 3 ≤ d) :
    ∀ᶠ n : ℕ+ in atTop,
      let L := Real.log (((n : ℕ) : ℝ)^d)
      variance d / (2 * L) ≤ scale d n ^ 2 ∧ scale d n ^ 2 ≤ 2 * variance d / L := by
  filter_upwards [centering_sq_bounds hd, centering_pos hd,
    (tendsto_log_size hd).eventually (eventually_gt_atTop 0)] with n hn hc hL
  have hv := variance_pos hd
  dsimp only [scale]
  rw [div_pow, div_le_div_iff₀ (mul_pos zero_lt_two hL) (pow_pos hc _),
    div_le_div_iff₀ (pow_pos hc _) hL]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hn.2 hv.le]
  · linarith only [mul_le_mul_of_nonneg_left hn.1 hv.le]

theorem threshold_sq_le (hd : 3 ≤ d) (δ : ℝ) :
    ∀ᶠ n : ℕ+ in atTop, threshold d n δ ^ 2 ≤
      (8 * variance d * d) * Real.log ((n : ℕ) : ℝ) := by
  filter_upwards [scale_sq_bounds hd, centering_sq_bounds hd,
    (tendsto_log_size hd).eventually (eventually_ge_atTop 1),
    (tendsto_log_size hd).eventually (eventually_ge_atTop (δ^2))] with n ha hb hn hδ
  let L := Real.log (((n : ℕ) : ℝ)^d)
  have hL : 0 < L := zero_lt_one.trans_le hn
  have hs : (scale d n * δ)^2 ≤ 2 * variance d := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hδ (sq_nonneg _)).trans ((le_div_iff₀ hL).mp ha.2)
  have h : threshold d n δ ^ 2 ≤ (8 * variance d) * L := by
    change 1 ≤ L at hn
    have hu : centering d n ^ 2 ≤ 2 * variance d * L := hb.2
    unfold threshold
    nlinarith [sq_nonneg (scale d n * δ - centering d n), variance_pos hd]
  simpa only [L, Real.log_pow, mul_assoc] using h

/-- Equation (18) from the error estimate (17). -/
theorem varianceAtThreshold_of_diagonalRate (diag : DiagonalRate) : VarianceAtThreshold := by
  intro d hd δ
  obtain ⟨C, hC, hdiag⟩ := diag d hd
  let p := 3 * (d : ℝ) / 2
  have hp : 0 < (((d-2 : ℕ) : ℝ)) := by exact_mod_cast (show 0 < d - 2 by omega)
  have hl := (isLittleO_log_rpow_rpow_atTop (p+1) hp).tendsto_div_nhds_zero.comp tendsto_side
  have hu := hl.const_mul (C * (8 * variance d * d))
  rw [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  filter_upwards [hdiag, threshold_sq_le hd δ, tendsto_side.eventually
    (eventually_gt_atTop 1)] with n hn hδ hside
  have hs := Real.log_pos hside
  apply le_trans (mul_le_mul hn hδ (sq_nonneg _) (by positivity))
  dsimp only [Function.comp_apply, p]
  rw [Real.rpow_natCast, Real.rpow_add_one hs.ne']
  exact le_of_eq (by ring)


/-- The exponential error in Lemma 2.8 beats every power of n even when ε = a_N γ. -/
theorem coupling_error_tendsto (hd : 3 ≤ d) (k : ℕ) {c₁ c₂ γ : ℝ}
    (h₁ : 0 < c₁) (h₂ : 0 < c₂) (hγ : 0 < γ) :
    Tendsto (fun n : ℕ+ => 4 * ((n : ℕ) : ℝ)^k *
      Real.exp (-c₁ * (scale d n * γ)^2 * ((n : ℕ) : ℝ)^c₂)) atTop (𝓝 0) := by
  have hv := variance_pos hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hlog := (isLittleO_log_rpow_rpow_atTop 2 h₂).tendsto_div_nhds_zero.comp tendsto_side
  have hsmall := hlog.const_mul ((k + 1 : ℝ) * 2 * d)
  rw [mul_zero] at hsmall
  have hzero := (tendsto_inv_atTop_zero.comp tendsto_side).const_mul 4
  rw [mul_zero] at hzero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
  · exact Eventually.of_forall fun n => by positivity
  filter_upwards [scale_sq_bounds hd, tendsto_side.eventually (eventually_gt_atTop 1),
    hsmall.eventually (eventually_lt_nhds (show 0 < c₁ * γ^2 * variance d by positivity))]
      with n ha hs hn
  let r : ℝ := ((n : ℕ) : ℝ)
  have hr : 0 < r := zero_lt_one.trans hs
  have hl : 0 < Real.log r := Real.log_pos hs
  have hpow : 0 < r ^ c₂ := Real.rpow_pos_of_pos hr _
  have hscale : variance d / (2 * ((d : ℝ) * Real.log r)) ≤ scale d n ^ 2 := by
    rw [← Real.log_pow]
    exact ha.1
  have hb : (k + 1 : ℝ) * Real.log r ≤ c₁ * (scale d n * γ)^2 * r ^ c₂ := by
    have hvb := (div_le_iff₀ (by positivity)).mp hscale
    change (k + 1 : ℝ) * 2 * d * (Real.log r ^ (2 : ℝ) / r ^ c₂) < _ at hn
    rw [← mul_div_assoc, div_lt_iff₀ hpow, Real.rpow_two] at hn
    apply le_of_mul_le_mul_right _ (show 0 < 2 * ((d : ℝ) * Real.log r) by positivity)
    linarith only [hn, mul_le_mul_of_nonneg_left hvb
      (show 0 ≤ c₁ * γ^2 * r ^ c₂ by positivity)]
  have he : Real.exp (-c₁ * (scale d n * γ)^2 * r ^ c₂) ≤
      Real.exp (-((↑(k+1) : ℝ) * Real.log r)) := by
    rw [Real.exp_le_exp, Nat.cast_add, Nat.cast_one]
    linarith
  rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hr] at he
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4 * r^k)).trans_eq ?_
  change 4 * r ^ k * (r ^ (k+1))⁻¹ = 4 * r⁻¹
  rw [pow_succ]
  field_simp

theorem interiorEstimate : InteriorEstimate := by
  intro d hd Q bound γ hγ _
  obtain ⟨c₁, c₂, h₁, h₂, hb⟩ := bound
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (coupling_error_tendsto hd d h₁ h₂ hγ)
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  filter_upwards [eventuallyPositiveScale d hd] with n ha
  apply le_trans _ (hb n (scale d n * γ) (mul_pos ha hγ))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  change ¬ ∀ x : Torus d n, interior x →
    |mark d n (ω.1 x) - mark d n (ω.2 (liftSite x))| ≤ γ at hω
  obtain ⟨x, hx⟩ := not_forall.mp hω
  obtain ⟨hi, hdiff⟩ := not_imp.mp hx
  refine ⟨x, hi, ?_⟩
  rw [mark, mark, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos ha,
    not_le, lt_div_iff₀ ha, mul_comm γ] at hdiff
  exact hdiff.le

end ZeroAverageGFF
