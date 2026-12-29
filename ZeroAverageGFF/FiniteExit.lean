module
public import ZeroAverageGFF.LatticeExit

/-! # Killed-walk occupation bounds and the first-exit identity -/

@[expose] public section
noncomputable section
open Finset Filter Set
open scoped Topology

namespace ZeroAverageGFF
variable {d : ℕ} {R : Type} [AddGroup R] [One R]

theorem killedStep_mono (V : Set (Fin d → R)) {f g : (Fin d → R) → ℝ} (h : f ≤ g) :
    killedStep V f ≤ killedStep V g := by
  intro x
  by_cases hx : x ∈ V <;> simp [killedStep, hx, step_mono h x]

theorem killedStep_div (V : Set (Fin d → R)) (f : (Fin d → R) → ℝ) (c : ℝ) :
    killedStep V (fun z => f z / c) = fun z => killedStep V f z / c := by
  funext x
  by_cases hx : x ∈ V <;> simp [killedStep, hx, step_div]

theorem killedStep_nonneg (V : Set (Fin d → R)) {f : (Fin d → R) → ℝ} (h : 0 ≤ f) :
    0 ≤ killedStep V f :=
  Set.indicator_nonneg (fun x _ => step_nonneg h x)

theorem killedStep_sum {ι : Type} (V : Set (Fin d → R)) (s : Finset ι)
    (f : ι → (Fin d → R) → ℝ) (x : Fin d → R) :
    killedStep V (fun z => ∑ i ∈ s, f i z) x = ∑ i ∈ s, killedStep V (f i) x := by
  by_cases hx : x ∈ V <;> simp [killedStep, hx, step_sum]

/-- A nonnegative function with uniform positive drift bounds the mean exit time. -/
theorem occupation_partial_sum_le_of_drift (V : Set (Fin d → R))
    (f : (Fin d → R) → ℝ) (hf : 0 ≤ f) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, V.indicator (fun _ => c) x + killedStep V f x ≤ f x)
    (x : Fin d → R) (n : ℕ) :
    ∑ k ∈ range n, (killedStep V)^[k] (V.indicator (fun _ => 1)) x ≤ f x / c := by
  let e := V.indicator (fun _ : Fin d → R => (1 : ℝ))
  induction n generalizing x with
  | zero => simpa using div_nonneg (hf x) hc.le
  | succ n ih =>
    rw [sum_range_succ']
    simp_rw [Function.iterate_succ_apply']
    rw [← killedStep_sum]
    apply (add_le_add_left (killedStep_mono V ih x) _).trans
    rw [congrFun (killedStep_div V f c) x]
    change killedStep V f x / c + e x ≤ f x / c
    rw [← mul_div_cancel_right₀ (e x) hc.ne', ← add_div]
    apply (div_le_div_iff_of_pos_right hc).mpr
    have eq : e x * c = V.indicator (fun _ => c) x := by
      by_cases hx : x ∈ V <;> simp [e, hx]
    rw [eq, add_comm]
    exact h x

theorem summable_occupation_one_of_drift (V : Set (Fin d → R))
    (f : (Fin d → R) → ℝ) (hf : 0 ≤ f) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, V.indicator (fun _ => c) x + killedStep V f x ≤ f x)
    (x : Fin d → R) :
    Summable (fun k : ℕ => (killedStep V)^[k] (V.indicator (fun _ => 1)) x) :=
  summable_of_sum_range_le (fun k => killed_iterate_nonneg V _
    (Set.indicator_nonneg (fun _ _ => zero_le_one)) k x)
    (occupation_partial_sum_le_of_drift V f hf hc h x)

theorem killedStep_one_le (V : Set (Fin d → R)) :
    killedStep V (fun _ => (1 : ℝ)) ≤ V.indicator (fun _ => 1) := by
  intro x
  by_cases hx : x ∈ V
  · simpa [killedStep, step, hx, mul_two, mul_comm] using (div_self_le_one ((d : ℝ) + d))
  · simp [killedStep, hx]

/-- Summability of a bounded source follows from finite mean exit time,
even when the source is nonzero outside the killed region. -/
theorem summable_killed_of_bounded (V : Set (Fin d → R)) (x : Fin d → R)
    (ht : Summable (fun k : ℕ => (killedStep V)^[k] (V.indicator (fun _ => 1)) x))
    (g : (Fin d → R) → ℝ) (B : ℝ) (hB : 0 ≤ B) (hg : ∀ y, |g y| ≤ B) :
    Summable (fun k : ℕ => (killedStep V)^[k] g x) := by
  have mul_rule (f : (Fin d → R) → ℝ) (c : ℝ) :
      killedStep V (fun z => c * f z) = fun z => c * killedStep V f z := by
    by_cases hc : c = 0
    · subst c
      ext z
      by_cases hz : z ∈ V <;> simp [killedStep, step, hz]
    · have he : (fun z => c * f z) = fun z => f z / c⁻¹ := by
        funext z; simp [div_eq_mul_inv, mul_comm]
      rw [he, killedStep_div]
      simp [div_eq_mul_inv, mul_comm]
  have hm (k : ℕ) (y : Fin d → R) :
      |(killedStep V)^[k+1] g y| ≤
        B * (killedStep V)^[k] (V.indicator (fun _ => 1)) y := by
    induction k generalizing y with
    | zero =>
      change |killedStep V g y| ≤ B * V.indicator (fun _ => 1) y
      rw [abs_le]
      have h₁ := killedStep_mono V (f := fun _ => -B) (g := g) (fun z => (abs_le.mp (hg z)).1) y
      have h₂ := killedStep_mono V (f := g) (g := fun _ => B) (fun z => (abs_le.mp (hg z)).2) y
      rw [show (fun _ : Fin d → R => -B) = fun _ => (-B) * 1 by simp, congrFun (mul_rule _ _) y,
        neg_mul] at h₁
      rw [show (fun _ : Fin d → R => B) = fun _ => B * 1 by simp, congrFun (mul_rule _ _) y] at h₂
      have hh := mul_le_mul_of_nonneg_left (killedStep_one_le V y) hB
      constructor <;> linarith
    | succ k ih =>
      rw [abs_le]
      simp only [Function.iterate_succ_apply'] at ih ⊢
      have h₁ := killedStep_mono V (f := fun z => -B * (killedStep V)^[k] (V.indicator fun _ => 1) z)
        (fun z => by simpa only [neg_mul] using (abs_le.mp (ih z)).1) y
      have h₂ := killedStep_mono V (fun z => (abs_le.mp (ih z)).2) y
      rw [congrFun (mul_rule _ _) y, neg_mul] at h₁
      rw [congrFun (mul_rule _ _) y] at h₂
      simpa only [Function.iterate_succ_apply'] using And.intro h₁ h₂
  apply (summable_nat_add_iff 1).mp
  exact Summable.of_norm_bounded (ht.mul_left B) (fun k => by simpa only [Real.norm_eq_abs] using hm k x)


/-- First-exit decomposition for a bounded solution to a discrete Poisson
equation, provided the occupation of the killed region has finite mean. -/
theorem first_exit_of_poisson_equation (V : Set (Fin d → R)) (x : Fin d → R)
    (G f : (Fin d → R) → ℝ)
    (ht : Summable (fun k : ℕ => (killedStep V)^[k] (V.indicator (fun _ => 1)) x))
    (hG : ∃ B ≥ 0, ∀ y, |G y| ≤ B) (hf : ∃ B ≥ 0, ∀ y, |f y| ≤ B)
    (hP : ∀ y, G y = f y + step G y) :
    G x = occupation V x f + atExit V x G := by
  obtain ⟨B, hB, hGb⟩ := hG
  obtain ⟨C, hC, hfb⟩ := hf
  let A := V.indicator f
  let E := Vᶜ.indicator G
  have ha := summable_killed_of_bounded V x ht A C hC (fun y => by
    by_cases hy : y ∈ V <;> simp [A, hy, hfb, hC])
  have hb := summable_killed_of_bounded V x ht E B hB (fun y => by
    by_cases hy : y ∈ V <;> simp [E, hy, hGb, hB])
  let H := fun k : ℕ => (killedStep V)^[k] G x
  have hs : Summable H := summable_killed_of_bounded V x ht G B hB hGb
  have hsplit : G = A + E + killedStep V G := by
    funext y
    by_cases hy : y ∈ V
    · simpa [A, E, hy, killedStep] using hP y
    · simp [A, E, hy, killedStep]
  have he (k : ℕ) : (killedStep V)^[k] A x + (killedStep V)^[k] E x =
      H k - H (k + 1) := by
    rw [eq_sub_iff_add_eq]
    change _ + (killedStep V)^[k+1] G x = (killedStep V)^[k] G x
    conv_rhs => rw [hsplit, killed_iterate_add, killed_iterate_add]
    rw [Function.iterate_succ_apply]
    rfl
  unfold occupation atExit
  change H 0 = (∑' k, (killedStep V)^[k] A x) + ∑' k, (killedStep V)^[k] E x
  rw [← ha.tsum_add hb]
  simp_rw [he]
  rw [hs.tsum_sub ((summable_nat_add_iff 1).mpr hs)]
  linarith only [hs.tsum_eq_zero_add]

end ZeroAverageGFF
