module
public import ZeroAverageGFF.TorusExitTime

/-! # Applying the first-exit decomposition to the torus Green equation -/

@[expose] public section
noncomputable section
open Set Finset

namespace ZeroAverageGFF

def TorusGreenEquation : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ (n : ℕ+) (x y : Torus d n),
    torusGreen x y =
      ((if x = y then 1 else 0) - 1 / ((n : ℕ) : ℝ)^d) +
        step (fun z => torusGreen z y) x

private theorem occupation_centered {d : ℕ} {n : ℕ+} (V : Set (Torus d n)) (x y : Torus d n)
    (h : V ⊂ univ) (hd : 0 < d) (c : ℝ) :
    occupation V x (fun z => (if z = y then 1 else 0) - c) =
      killedGreen V x y - c * occupation V x (fun _ => 1) := by
  classical
  let e : Torus d n → ℝ := V.indicator (fun _ => 1)
  let f : Torus d n → ℝ := V.indicator (fun z => if z = y then 1 else 0)
  have he : V.indicator (fun z => (if z = y then 1 else 0) - c) =
      f + (fun z => (-c) * e z) := by
    funext z
    by_cases hz : z ∈ V <;> simp [f, e, hz, sub_eq_add_neg]
  have hs := summable_torus_exit hd V h x
  have hf : Summable (fun k : ℕ => (killedStep V)^[k] f x) := by
    apply summable_killed_of_bounded V x hs f 1 zero_le_one
    intro z
    by_cases hzy : z = y
    · subst z; by_cases hz : y ∈ V <;> simp [f, hz]
    · by_cases hz : z ∈ V <;> simp [f, hz, hzy]
  have hm : Summable (fun k : ℕ => (-c) * (killedStep V)^[k] e x) := hs.mul_left _
  unfold occupation killedGreen
  rw [he]
  simp only [killed_iterate_add, Pi.add_apply, killedIterate_mul]
  rw [hf.tsum_add hm, tsum_mul_left, neg_mul, ← sub_eq_add_neg]
  rfl

/-- Lemma 2.6 follows from the centered Poisson equation on the torus. -/
theorem lemma_2_6_of_poisson_equation (hP : TorusGreenEquation) : Lemma26 := by
  classical
  intro d hd n V hV x y
  let G := fun z : Torus d n => torusGreen z y
  let c := 1 / ((n : ℕ) : ℝ)^d
  let f := fun z : Torus d n => (if z = y then 1 else 0) - c
  have bounded (g : Torus d n → ℝ) : ∃ B ≥ 0, ∀ z, |g z| ≤ B :=
    ⟨∑ z, |g z|, sum_nonneg fun _ _ => abs_nonneg _,
      fun z => single_le_sum (f := fun w => |g w|) (fun _ _ => abs_nonneg _) (mem_univ z)⟩
  have he := first_exit_of_poisson_equation V x G f (summable_torus_exit (by omega) V hV x)
    (bounded G) (bounded f) (fun z => hP d hd n z y)
  rw [show occupation V x f = _ from occupation_centered V x y hV (by omega) c] at he
  unfold G c at he
  rw [one_div, ← div_eq_inv_mul] at he
  linarith only [he]


theorem transition_le_one {d : ℕ} {R : Type} [AddGroup R] [One R] [DecidableEq R]
    (k : ℕ) (x y : Fin d → R) : transition k x y ≤ 1 := by
  induction k generalizing x with
  | zero =>
    rw [transition_zero]
    split <;> norm_num
  | succ k ih =>
    rw [transition_succ]
    apply (step_mono (g := fun _ => 1) ih x).trans
    unfold step
    simp [← two_mul, mul_comm (d : ℝ) 2, div_self_le_one]

@[simp] theorem heatKernel_zero {d : ℕ} {n : ℕ+} (x y : Torus d n) :
    heatKernel 0 x y = if x = y then 1 else 0 := by
  unfold heatKernel
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]


theorem heatKernel_summable {d : ℕ} {n : ℕ+} (t : ℝ) (x y : Torus d n) :
    Summable (fun k => Real.exp (-t) * t^k / (k.factorial : ℝ) * transition k x y) := by
  apply Summable.of_norm_bounded ((Real.summable_pow_div_factorial |t|).mul_left (Real.exp (-t)))
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
    show |(k.factorial : ℝ)| = (k.factorial : ℝ) from abs_of_nonneg (by positivity), abs_pow, abs_of_nonneg (transition_nonneg k x y)]
  rw [mul_div_assoc]
  exact mul_le_of_le_one_right (by positivity) (transition_le_one k x y)

end ZeroAverageGFF
