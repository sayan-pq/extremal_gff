module
public import ZeroAverageGFF.TorusPoissonExit
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Differentiating the Poissonized transition kernel -/

@[expose] public section
noncomputable section
open Set Filter Finset
open scoped Topology

namespace ZeroAverageGFF

private def exponentialSeries (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, t^k / (k.factorial : ℝ) * a k

private theorem exponentialSeries_summable (a : ℕ → ℝ) (ha : ∀ k, |a k| ≤ 1) (t : ℝ) :
    Summable (fun k : ℕ => t^k / (k.factorial : ℝ) * a k) := by
  apply Summable.of_norm_bounded (Real.summable_pow_div_factorial |t|)
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    show |(k.factorial : ℝ)| = (k.factorial : ℝ) from abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (ha k)

private theorem exponentialSeries_deriv (a : ℕ → ℝ) (ha : ∀ k, |a k| ≤ 1) (t : ℝ) :
    HasDerivAt (exponentialSeries a) (exponentialSeries (fun k => a (k+1)) t) t := by
  let g := fun (k : ℕ) (s : ℝ) => s^(k+1) / ((k+1).factorial : ℝ) * a (k+1)
  let g' := fun (k : ℕ) (s : ℝ) => s^k / (k.factorial : ℝ) * a (k+1)
  let R := |t| + 1
  have hR : 0 ≤ R := by unfold R; positivity
  have ht : t ∈ Ioo (-R) R := by unfold R; exact ⟨by linarith [neg_le_abs t], by linarith [le_abs_self t]⟩
  have hg (k : ℕ) (s : ℝ) : HasDerivAt (g k) (g' k s) s := by
    have h := (((hasDerivAt_id s).pow (k+1)).div_const ((k+1).factorial : ℝ)).mul_const (a (k+1))
    convert h using 1 <;> try rfl
    unfold g'
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, mul_one]
    have hk : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [id_eq]
    field_simp
  have hb (k : ℕ) (s : ℝ) (hs : s ∈ Ioo (-R) R) :
      ‖g' k s‖ ≤ R^k / (k.factorial : ℝ) := by
    unfold g'
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      show |(k.factorial : ℝ)| = (k.factorial : ℝ) from abs_of_nonneg (by positivity)]
    apply (mul_le_of_le_one_right (by positivity) (ha _)).trans
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      (abs_le.mpr ⟨hs.1.le, hs.2.le⟩) _) (by positivity)
  have hh := hasDerivAt_tsum_of_isPreconnected (Real.summable_pow_div_factorial R)
    isOpen_Ioo isPreconnected_Ioo (fun k s _ => hg k s) hb ht
    ((summable_nat_add_iff 1).mpr (exponentialSeries_summable a ha t)) ht
  have hfun : exponentialSeries a = fun s => a 0 + ∑' k, g k s := by
    funext s
    unfold exponentialSeries
    rw [(exponentialSeries_summable a ha s).tsum_eq_zero_add]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    rfl
  rw [hfun]
  exact hh.const_add _

private theorem transition_abs_le_one {d : ℕ} {n : ℕ+} (k : ℕ) (x y : Torus d n) :
    |transition k x y| ≤ 1 := by
  rw [abs_of_nonneg (transition_nonneg k x y)]
  exact transition_le_one k x y

theorem hasDerivAt_heatKernel {d : ℕ} {n : ℕ+} (t : ℝ) (x y : Torus d n) :
    HasDerivAt (fun s => heatKernel s x y)
      (step (fun z => heatKernel t z y) x - heatKernel t x y) t := by
  let a := fun k => transition k x y
  have ha := exponentialSeries_deriv a (fun k => transition_abs_le_one k x y) t
  have hf (s : ℝ) : heatKernel s x y = Real.exp (-s) * exponentialSeries a s := by
    unfold heatKernel exponentialSeries
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    ring
  simp_rw [hf]
  have hd := ((hasDerivAt_id t).neg.exp).mul ha
  convert hd using 1 <;> try rfl
  have hsum (z : Torus d n) : HasSum
      (fun k => Real.exp (-t) * t^k / (k.factorial : ℝ) * transition k z y)
      (heatKernel t z y) := (heatKernel_summable t z y).hasSum
  have hs := step_hasSum hsum x
  have he (k : ℕ) : step (fun z => Real.exp (-t) * t^k / (k.factorial : ℝ) *
      transition k z y) x = Real.exp (-t) * t^k / (k.factorial : ℝ) * transition (k+1) x y := by
    rw [transition_succ]
    unfold step
    simp_rw [← mul_add, ← mul_sum, mul_div_assoc]
  rw [← hs.tsum_eq]
  simp_rw [he]
  unfold exponentialSeries
  rw [← tsum_mul_left]
  have ht : (∑' k : ℕ, Real.exp (-t) * (t ^ k / (k.factorial : ℝ) * a (k+1))) =
      ∑' k : ℕ, Real.exp (-t) * t^k / (k.factorial : ℝ) * transition (k+1) x y :=
    tsum_congr fun _ => by unfold a; ring
  simp only [Pi.neg_apply, id_eq]
  rw [← ht, tsum_mul_left, tsum_mul_left]
  ring

end ZeroAverageGFF
