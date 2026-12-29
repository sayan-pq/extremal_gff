module
public import ZeroAverageGFF.DiagonalComparison

/-! # Equation (17) from the Green-function estimates in §2.2 -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology

namespace ZeroAverageGFF

theorem exponential_remainder {d : ℕ} (hd : 3 ≤ d) {r c : ℝ}
    (hr : 0 < r) (hl : 0 ≤ Real.log r) (hc : 0 < c)
    (h : ((3*d+1 : ℕ) : ℝ) / c ≤ Real.log r) :
    r * (r * Real.log r)^(d+1) * Real.exp (-c * Real.log r^2) ≤ 1 / r^(d-2) := by
  have he : Real.exp (-c * Real.log r^2) ≤ (r^(3*d+1))⁻¹ := by
    conv_rhs => rw [← Real.exp_log hr, ← Real.exp_natCast_mul, ← Real.exp_neg]
    rw [Real.exp_le_exp]
    have h' := (div_le_iff₀ hc).mp h
    nlinarith only [mul_le_mul_of_nonneg_right h' hl]
  have hb : r * Real.log r ≤ r*r :=
    mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hr).trans (by linarith)) hr.le
  have hbound := mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hr.le hl) hb (d+1)) hr.le)
    he (Real.exp_pos _).le (by positivity : 0 ≤ r * (r*r)^(d+1))
  refine hbound.trans_eq ?_
  rw [mul_pow, ← pow_add, ← pow_succ', inv_eq_one_div, mul_one_div]
  apply (div_eq_div_iff (pow_ne_zero _ hr.ne') (pow_ne_zero _ hr.ne')).mpr
  rw [one_mul, ← pow_add]
  congr 1
  omega

/-- The paper's diagonal estimate follows from Lemmas 2.4, 2.6 and 2.7.
Lemma 2.5 is supplied by the proved lattice first-exit identity. -/
theorem diagonalRate_of_green (lattice : Lemma24) (exit : Lemma26) (torus : Lemma27) :
    DiagonalRate := by
  intro d hd
  obtain ⟨_, A, hA₀, hA, hlat⟩ := lattice d hd
  obtain ⟨B, C, c, hB, hC, hc, htor⟩ := torus d hd
  have hApos := hA₀.trans_le hA
  let m := d-2
  let p := 3 * (d : ℝ) / 2
  refine ⟨A * 8^m + B * 8^m + C + 4*d, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (8 : ℕ+),
    (Real.tendsto_log_atTop.comp tendsto_side).eventually
      (eventually_ge_atTop (max 1 (((3*d+1 : ℕ) : ℝ) / c)))] with n hn hl
  let r : ℝ := ((n : ℕ) : ℝ)
  have hn' : 8 ≤ (n : ℕ) := hn
  have hr : 0 < r := by unfold r; exact_mod_cast n.pos
  have hlog : 1 ≤ Real.log r := (le_max_left _ _).trans hl
  have hlog_pos : 0 < Real.log r := zero_lt_one.trans_le hlog
  have hp : 1 ≤ Real.log r ^ p := Real.one_le_rpow hlog (by unfold p; positivity)
  have hrem := exponential_remainder hd hr (zero_le_one.trans hlog) hc ((le_max_right _ _).trans hl)
  have hquarter : r / 8 ≤ (((n : ℕ) / 4 : ℕ) : ℝ) := by
    have hq : (n : ℕ) < ((n : ℕ)/4)*4+4 := by omega
    have hq' : r < (((n : ℕ)/4 : ℕ) : ℝ)*4+4 := by unfold r; exact_mod_cast hq
    have h8 : (8 : ℝ) ≤ r := by unfold r; exact_mod_cast hn'
    linarith
  have hx : innerCenter d n ∈ torusInnerBox d n := innerCenter_mem (by omega)
  have hbL (z) (hz : z ∈ exteriorBoundary (latticeInnerBox d n)) :
      |latticeGreen z (liftSite (innerCenter d n))| ≤ A / (r / 8)^m := by
    have hdist := (show r / 8 ≤ r / 4 by linarith).trans (lattice_boundary_dist hn' hz)
    have hneq : z ≠ liftSite (innerCenter d n) := fun he => hz.1 (he ▸ hx)
    rw [abs_of_nonneg (latticeGreen_nonneg _ _)]
    exact (hlat _ _ hneq).2.trans (div_le_div_of_nonneg_left (hA₀.le.trans hA)
      (pow_pos (by positivity) _) (pow_le_pow_left₀ (by positivity) hdist _))
  have hbT (z) (hz : z ∈ exteriorBoundary (torusInnerBox d n)) :
      |torusGreen z (innerCenter d n)| ≤ B * Real.log r ^ p / (r / 8)^m + C / r^m := by
    have hdist := hquarter.trans (torus_boundary_dist hn' hz)
    have hneq : z ≠ innerCenter d n := fun he => hz.1 (he ▸ hx)
    apply (htor n z _ hneq).trans
    apply add_le_add
    · exact div_le_div_of_nonneg_left (by positivity) (pow_pos (by positivity) _)
        (pow_le_pow_left₀ (by positivity) hdist _)
    · calc
        _ = C * (r * (r * Real.log r)^(d+1) * Real.exp (-c * Real.log r^2)) := by
          dsimp only [r]; ring
        _ ≤ _ := by rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hrem hC.le
  have h := diagonal_comparison hd exit _ hx (by positivity) (by positivity) hbL hbT
  change varianceError d n ≤ _ / _
  apply h.trans
  change A / (r / 8)^m + (B * Real.log r ^ p / (r / 8)^m + C / r^m) +
      4 * (d : ℝ) * r^2 / r^d ≤ _
  have he : 4 * (d : ℝ) * r^2 / r^d = 4*d / r^m := by
    have hm : d = m + 2 := by dsimp [m]; omega
    rw [show r^d = r^m * r^2 from (congrArg (fun k : ℕ => r^k) hm).trans (pow_add _ _ _)]
    field_simp
  rw [he, div_pow, div_div_eq_mul_div, div_div_eq_mul_div]
  apply (le_div_iff₀ (pow_pos hr _)).mpr
  change _ ≤ (A * 8^m + B * 8^m + C + 4*d) * Real.log r ^ p
  field_simp
  change (A * 8^m + (8^m * B * Real.log r^p + C) + 4*d) * r^m ≤
    r^m * Real.log r^p * (8^m * (A+B) + C + 4*d)
  -- Cancel the common positive power after putting it on the right.
  calc
    _ ≤ ((8^m * (A+B) + C + 4*d) * Real.log r^p) * r^m := by
      apply mul_le_mul_of_nonneg_right _ (pow_pos hr _).le
      nlinarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ A * 8^m + C + 4*d by positivity)]
    _ = _ := by ring

end ZeroAverageGFF
