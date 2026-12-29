module
public import ZeroAverageGFF.Model
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace ZeroAverageGFF
variable {d : ℕ}

/-!
# Transience by a strictly superharmonic function

The function (100000 + |x|²)^(-1/4) has strictly negative discrete Laplacian
everywhere for d ≥ 3. A multiple of this function bounds the expected number
of visits to any prescribed site, uniformly over finite time horizons.
-/

namespace Barrier

def radius (x : Lattice d) : ℝ := 100000 + ∑ i, (x i : ℝ) ^ 2

def potential (x : Lattice d) : ℝ := 1 / Real.sqrt (Real.sqrt (radius x))

lemma radius_pos (x : Lattice d) : 0 < radius x := by unfold radius; positivity

lemma potential_pos (x : Lattice d) : 0 < potential x := by
  have := radius_pos x
  unfold potential
  positivity

lemma radius_add (x : Lattice d) (i : Fin d) :
    radius (x + Pi.single i 1) = radius x + (1 + 2 * (x i : ℝ)) := by
  unfold radius
  rw [add_assoc]
  congr 1
  conv_rhs =>
    rhs
    rw [← show (∑ j : Fin d, if j = i then (1 + 2 * (x i : ℝ)) else 0) =
      1 + 2 * (x i : ℝ) from by simp]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst j
    simp
    ring
  · simp [h]

lemma radius_sub (x : Lattice d) (i : Fin d) :
    radius (x - Pi.single i 1) = radius x + (1 - 2 * (x i : ℝ)) := by
  unfold radius
  rw [add_assoc]
  congr 1
  conv_rhs =>
    rhs
    rw [← show (∑ j : Fin d, if j = i then (1 - 2 * (x i : ℝ)) else 0) =
      1 - 2 * (x i : ℝ) from by simp]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst j
    simp
    ring
  · simp [h]

def quadratic (t : ℝ) := 1 - t / 4 + 7 / 40 * t ^ 2

/-- A one-sided quadratic estimate on a fixed interval, by two squarings. -/
lemma quadratic_bound (t : ℝ) (hlo : -(1/100) ≤ t) (hhi : t ≤ 1/100) :
    1 ≤ quadratic t ^ 4 * (1 + t) := by
  have h1 : 1 - t / 2 + 2 / 5 * t ^ 2 ≤ quadratic t ^ 2 := by
    unfold quadratic
    linarith only [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 7*t by linarith),
      sq_nonneg (t^2)]
  have h2 : 1 - t + 26 / 25 * t ^ 2 ≤ (1 - t / 2 + 2 / 5 * t ^ 2) ^ 2 := by
    linarith only [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 40*t by linarith),
      sq_nonneg (t^2)]
  have h3 : 1 ≤ (1 - t + 26 / 25 * t ^ 2) * (1 + t) := by
    linarith only [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 + 26*t by linarith)]
  apply h3.trans
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  rw [show 4 = 2 * 2 from rfl, pow_mul]
  exact h2.trans (pow_le_pow_left₀ (by nlinarith [sq_nonneg t]) h1 2)

lemma shifted (r a : ℝ) (hr : 0 < r) (hl : -(1/100) ≤ a / r) (hu : a / r ≤ 1/100) :
    1 / Real.sqrt (Real.sqrt (r + a)) ≤
      quadratic (a/r) * (1 / Real.sqrt (Real.sqrt r)) := by
  have hq : 0 < quadratic (a/r) := by
    unfold quadratic
    nlinarith [sq_nonneg (a/r)]
  have hra : 0 < r + a := by
    have := (le_div_iff₀ hr).mp hl
    linarith
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hra.le, ← pow_mul]
  have hb := mul_le_mul_of_nonneg_right (quadratic_bound (a/r) hl hu) hr.le
  rw [one_mul, mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ hr.ne'] at hb
  exact hb

lemma pair_bound (x : Lattice d) (i : Fin d) :
    potential (x + Pi.single i 1) + potential (x - Pi.single i 1) ≤
      (2 + (7 / 20 + 7 / 5 * (x i : ℝ)^2 - radius x / 2) / radius x ^ 2) * potential x := by
  have hr := radius_pos x
  have h : 100000 + (x i : ℝ)^2 ≤ radius x :=
    add_le_add_right (single_le_sum (f := fun j => (x j : ℝ)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)) _
  have p := sq_nonneg ((x i : ℝ) + 100)
  have m := sq_nonneg ((x i : ℝ) - 100)
  unfold potential
  rw [radius_add, radius_sub]
  refine (add_le_add (shifted _ _ hr ((le_div_iff₀ hr).mpr (by linarith))
      ((div_le_iff₀ hr).mpr (by linarith)))
    (shifted _ _ hr ((le_div_iff₀ hr).mpr (by linarith))
      ((div_le_iff₀ hr).mpr (by linarith)))).trans_eq ?_
  unfold quadratic
  field_simp
  ring

lemma strict (hd : 3 ≤ d) (x : Lattice d) : step potential x < potential x := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hr := radius_pos x
  have hsum : (∑ i, (7 / 20 + 7 / 5 * (x i : ℝ)^2 - radius x / 2)) < 0 := by
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hl : 100000 ≤ radius x := le_add_of_nonneg_right (by positivity)
    have eq : (∑ i, (x i : ℝ)^2) = radius x - 100000 := by unfold radius; ring
    rw [eq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr hl)]
  apply (div_lt_iff₀ (by linarith : 0 < 2 * (d : ℝ))).mpr
  apply lt_of_le_of_lt (sum_le_sum (s := univ) (fun i _ => pair_bound x i))
  rw [← sum_mul, sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_comm (potential x), mul_comm (d : ℝ) 2]
  exact mul_lt_mul_of_pos_right (add_lt_of_neg_right _ (div_neg_of_neg_of_pos hsum
    (pow_pos hr _))) (potential_pos x)

end Barrier

section Walk

variable {R : Type} [AddGroup R] [One R]

theorem step_mono {f g : (Fin d → R) → ℝ} (h : f ≤ g) : step f ≤ step g :=
  fun _ => div_le_div_of_nonneg_right
    (sum_le_sum fun _ _ => add_le_add (h _) (h _)) (by positivity)

theorem step_nonneg {f : (Fin d → R) → ℝ} (h : 0 ≤ f) : 0 ≤ step f := by
  intro x
  exact div_nonneg (sum_nonneg fun _ _ => add_nonneg (h _) (h _)) (by positivity)

theorem step_sum {ι : Type} (s : Finset ι) (f : ι → (Fin d → R) → ℝ) (x : Fin d → R) :
    step (fun z => ∑ i ∈ s, f i z) x = ∑ i ∈ s, step (f i) x := by
  simp only [step, ← sum_add_distrib, ← sum_div]
  rw [sum_comm]

theorem step_div (f : (Fin d → R) → ℝ) (c : ℝ) (x : Fin d → R) :
    step (fun z => f z / c) x = step f x / c := by
  simp only [step, ← add_div, ← sum_div]
  exact div_right_comm _ _ _

variable [DecidableEq R]

theorem transition_succ (k : ℕ) (x y : Fin d → R) :
    transition (k+1) x y = step (fun z => transition k z y) x := by
  unfold transition
  rw [Function.iterate_succ_apply']

@[simp] theorem transition_zero (x y : Fin d → R) :
    transition 0 x y = if x = y then 1 else 0 := rfl

theorem transition_nonneg (k : ℕ) (x y : Fin d → R) : 0 ≤ transition k x y := by
  induction k generalizing x with
  | zero => simp only [transition_zero]; split <;> simp
  | succ k ih =>
    rw [transition_succ]
    exact step_nonneg (f := fun z => transition k z y) (fun z => ih z) x

end Walk

/-- Finite expected occupation time of every lattice site for d ≥ 3. -/
theorem summable_transition (hd : 3 ≤ d) (x y : Lattice d) :
    Summable (fun k => transition k x y) := by
  let f : Lattice d → ℝ := Barrier.potential
  let c := f y - step f y
  have hc : 0 < c := sub_pos.mpr (Barrier.strict hd y)
  apply summable_of_sum_range_le (c := f x / c) (fun k => transition_nonneg k x y)
  intro n
  induction n generalizing x with
  | zero =>
    rw [range_zero, sum_empty]
    exact (div_pos (Barrier.potential_pos x) hc).le
  | succ n ih =>
    rw [sum_range_succ', transition_zero]
    simp_rw [transition_succ]
    rw [← step_sum]
    apply le_trans (add_le_add_left (step_mono
      (f := fun z => ∑ i ∈ range n, transition i z y) (g := fun z => f z / c) ih x) _)
    rw [step_div]
    split
    next h =>
      subst x
      rw [← div_self hc.ne', ← add_div]
      exact le_of_eq (by unfold c; ring)
    next =>
      rw [add_zero]
      exact div_le_div_of_nonneg_right (Barrier.strict hd x).le hc.le

theorem variance_one_le (hd : 3 ≤ d) : 1 ≤ variance d := by
  simpa only [transition_zero, ite_true, variance, latticeGreen] using
    (summable_transition hd (0 : Lattice d) 0).le_tsum 0
      (fun k _ => transition_nonneg k (0 : Lattice d) 0)

theorem variance_pos (hd : 3 ≤ d) : 0 < variance d :=
  zero_lt_one.trans_le (variance_one_le hd)

end ZeroAverageGFF
