module
public import ZeroAverageGFF.LatticeExit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # The holding-step reduction for the lattice Green function -/

@[expose] public section
noncomputable section
open Finset

namespace ZeroAverageGFF
variable {d : ℕ}

/-- Take a holding step with probability `e`. -/
def lazyLatticeStep (e : ℝ) (f : Lattice d → ℝ) (x : Lattice d) : ℝ :=
  e * f x + (1-e) * step f x

def lazyLatticeTransition (e : ℝ) (k : ℕ) (x y : Lattice d) : ℝ :=
  (lazyLatticeStep e)^[k] (fun z => if z = y then 1 else 0) x

theorem lazyLatticeTransition_succ (e : ℝ) (k : ℕ) (x y : Lattice d) :
    lazyLatticeTransition e (k+1) x y =
      lazyLatticeStep e (fun z => lazyLatticeTransition e k z y) x := by
  unfold lazyLatticeTransition
  rw [Function.iterate_succ_apply']

def lazyLatticeGreen (e : ℝ) (x y : Lattice d) : ℝ :=
  ∑' k : ℕ, lazyLatticeTransition e k x y

private theorem lazyLatticeStep_mono {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) :
    Monotone (lazyLatticeStep (d := d) e) :=
  fun _ _ h x => add_le_add (mul_le_mul_of_nonneg_left (h x) he)
    (mul_le_mul_of_nonneg_left (step_mono h x) (sub_nonneg.mpr he'))

private theorem lazyLatticeStep_add (e : ℝ) (f g : Lattice d → ℝ) :
    lazyLatticeStep e (f+g) = lazyLatticeStep e f + lazyLatticeStep e g := by
  ext x
  simp only [lazyLatticeStep, Pi.add_apply, step_add]
  ring

private theorem lazyLatticeStep_hasSum (e : ℝ) {u : ℕ → Lattice d → ℝ} {v : Lattice d → ℝ}
    (hu : ∀ x, HasSum (fun k => u k x) (v x)) (x : Lattice d) :
    HasSum (fun k => lazyLatticeStep e (u k) x) (lazyLatticeStep e v x) :=
  ((hu x).mul_left e).add ((step_hasSum hu x).mul_left (1-e))

private theorem partial_kernel_le_of_equation {F : Type*} {P : (F → ℝ) → F → ℝ}
    (hmono : Monotone P) (hadd : ∀ a b, P (a+b) = P a + P b)
    {f v : F → ℝ} (hv : 0 ≤ v) (heq : v = f + P v) (m : ℕ) (x : F) :
    ∑ j ∈ range m, P^[j] f x ≤ v x := by
  induction m generalizing x with
  | zero => simpa using hv x
  | succ m ih =>
    rw [sum_range_succ']
    have hsum (n : ℕ) : ∑ j ∈ range n, P^[j+1] f =
        P (∑ j ∈ range n, P^[j] f) := by
      have hzero : P 0 = 0 := by
        have h := hadd 0 0
        rw [zero_add] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm)
      induction n with
      | zero => simp [hzero]
      | succ n hprev =>
        rw [sum_range_succ, sum_range_succ, hadd, ← hprev, Function.iterate_succ_apply']
    have h := hmono (show ∑ j ∈ range m, P^[j] f ≤ v from fun z => by
      rw [Finset.sum_apply]
      exact ih z) x
    rw [← hsum m, Finset.sum_apply] at h
    rw [Function.iterate_zero_apply, add_comm, congrFun heq x]
    exact add_le_add_right h _

private theorem step_mul_left (a : ℝ) (f : Lattice d → ℝ) (x : Lattice d) :
    step (fun z => a * f z) x = a * step f x := by
  simp only [step, ← mul_add, ← mul_sum, mul_div_assoc]

theorem lazyLatticeTransition_nonneg {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (k : ℕ) (x y : Lattice d) : 0 ≤ lazyLatticeTransition e k x y := by
  induction k generalizing x with
  | zero =>
    change 0 ≤ (if x = y then (1 : ℝ) else 0)
    split <;> positivity
  | succ k ih =>
    change 0 ≤ (lazyLatticeStep e)^[k+1] _ x
    rw [Function.iterate_succ_apply']
    exact add_nonneg (mul_nonneg he (ih x)) (mul_nonneg (sub_nonneg.mpr he') (step_nonneg ih x))

private theorem lazyLatticeGreen_partial_le {e : ℝ} (he : 0 ≤ e) (he' : e < 1)
    (hd : 3 ≤ d) (x y : Lattice d) (m : ℕ) :
    ∑ j ∈ range m, lazyLatticeTransition e j x y ≤ (1/(1-e)) * latticeGreen x y := by
  let v (z : Lattice d) := (1/(1-e)) * latticeGreen z y
  let f (z : Lattice d) : ℝ := if z = y then 1 else 0
  have hden : 0 < 1-e := sub_pos.mpr he'
  have hv : 0 ≤ v := fun z => mul_nonneg (by positivity) (latticeGreen_nonneg z y)
  have hEq : v = f + lazyLatticeStep e v := by
    funext z
    simp only [Pi.add_apply, lazyLatticeStep, v, step_mul_left]
    have h := latticeGreen_equation hd z y
    change latticeGreen z y = f z + step (fun z => latticeGreen z y) z at h
    field_simp
    linear_combination (1-e) * h
  exact partial_kernel_le_of_equation (lazyLatticeStep_mono he he'.le)
    (lazyLatticeStep_add e) hv hEq m x

theorem summable_lazyLatticeTransition {e : ℝ} (he : 0 ≤ e) (he' : e < 1)
    (hd : 3 ≤ d) (x y : Lattice d) : Summable (fun k => lazyLatticeTransition e k x y) :=
  summable_of_sum_range_le (lazyLatticeTransition_nonneg he he'.le · x y)
    (lazyLatticeGreen_partial_le he he' hd x y)

/-- Lawler–Limic (4.5): holding with probability `e` multiplies the Green
function by the reciprocal of the probability of a move. -/
theorem lazyLatticeGreen_eq {e : ℝ} (he : 0 ≤ e) (he' : e < 1)
    (hd : 3 ≤ d) (x y : Lattice d) :
    lazyLatticeGreen e x y = latticeGreen x y / (1-e) := by
  let H (z : Lattice d) := lazyLatticeGreen e z y
  let f (z : Lattice d) : ℝ := if z = y then 1 else 0
  have hsum (z : Lattice d) := summable_lazyLatticeTransition he he' hd z y
  have hEq (z : Lattice d) : H z = f z + lazyLatticeStep e H z := by
    have ht := lazyLatticeStep_hasSum e (fun z => (hsum z).hasSum) z
    simp only [← lazyLatticeTransition_succ] at ht
    change HasSum _ (lazyLatticeStep e H z) at ht
    rw [← ht.tsum_eq]
    exact (hsum z).tsum_eq_zero_add
  have hden : 0 < 1-e := sub_pos.mpr he'
  have hH : 0 ≤ H := fun z => tsum_nonneg fun k => lazyLatticeTransition_nonneg he he'.le k z y
  let v (z : Lattice d) := (1-e) * H z
  have hv : 0 ≤ v := fun z => mul_nonneg hden.le (hH z)
  have hEq' : v = f + step v := by
    funext z
    have h := hEq z
    rw [lazyLatticeStep] at h
    simp only [v, Pi.add_apply, step_mul_left]
    linarith only [h]
  have hlo : latticeGreen x y ≤ v x := by
    apply le_of_tendsto' (summable_transition hd x y).hasSum.tendsto_sum_nat
    intro m
    exact partial_kernel_le_of_equation (fun _ _ => step_mono) step_add hv hEq' m x
  have hhi : H x ≤ (1/(1-e)) * latticeGreen x y :=
    le_of_tendsto' (hsum x).hasSum.tendsto_sum_nat (lazyLatticeGreen_partial_le he he' hd x y)
  apply le_antisymm
  · simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm ((1-e)⁻¹)] using hhi
  · exact (div_le_iff₀ hden).mpr (by simpa only [v, H, mul_comm (1-e)] using hlo)


/-- The characteristic function of the symmetric lattice step with holding,
expressed as a real function because opposite orientations are equiprobable. -/
def lazyLatticeCharacteristic (e : ℝ) (θ : Fin d → ℝ) : ℝ :=
  e + (1-e) * (∑ i, Real.cos (θ i)) / d

theorem abs_lazyLatticeCharacteristic_lt_one {e : ℝ} (he : 0 < e) (he' : e < 1)
    (hd : 0 < d) {θ : Fin d → ℝ} (hθ : θ ≠ 0) (hbox : ∀ i, |θ i| ≤ Real.pi) :
    |lazyLatticeCharacteristic e θ| < 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ha : 0 < 1-e := sub_pos.mpr he'
  have hlow : -(d : ℝ) ≤ ∑ i, Real.cos (θ i) := by
    simpa using sum_le_sum (s := (univ : Finset (Fin d))) (fun i _ => Real.neg_one_le_cos (θ i))
  obtain ⟨i, hi⟩ : ∃ i, θ i ≠ 0 := by
    by_contra! h
    exact hθ (funext h)
  have hstrict : Real.cos (θ i) < 1 := by
    have hb := abs_le.mp (hbox i)
    refine lt_of_le_of_ne (Real.cos_le_one _) ?_
    intro hc
    exact hi ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hb.1, Real.pi_pos])
      (by linarith [hb.2, Real.pi_pos])).mp hc)
  have hhigh : (∑ i, Real.cos (θ i)) < (d : ℝ) := by
    simpa using sum_lt_sum (s := (univ : Finset (Fin d)))
      (fun i _ => Real.cos_le_one (θ i)) ⟨i, mem_univ _, hstrict⟩
  rw [abs_lt, lazyLatticeCharacteristic, mul_div_assoc]
  have hl : -1 ≤ (∑ i, Real.cos (θ i)) / (d : ℝ) :=
    (le_div_iff₀ hd').mpr (by simpa using hlow)
  have hu : (∑ i, Real.cos (θ i)) / (d : ℝ) < 1 :=
    (div_lt_iff₀ hd').mpr (by simpa using hhigh)
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hl ha.le, he]
  · nlinarith only [mul_lt_mul_of_pos_left hu ha]


theorem lazyLatticeStep_cos (e : ℝ) (θ : Fin d → ℝ) (x : Lattice d) :
    lazyLatticeStep e (fun z => Real.cos (∑ i, θ i * (z i : ℝ))) x =
      lazyLatticeCharacteristic e θ * Real.cos (∑ i, θ i * (x i : ℝ)) := by
  classical
  let a := ∑ i, θ i * (x i : ℝ)
  have hsingle (i : Fin d) : (∑ j : Fin d, θ j * (((Pi.single i (1 : ℤ) : Lattice d) j) : ℝ)) = θ i := by
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have hplus (i : Fin d) :
      (∑ j, θ j * ((((x + Pi.single i 1 : Lattice d)) j : ℤ) : ℝ)) = a + θ i := by
    simp only [Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib, hsingle, a]
  have hminus (i : Fin d) :
      (∑ j, θ j * ((((x - Pi.single i 1 : Lattice d)) j : ℤ) : ℝ)) = a - θ i := by
    simp only [Pi.sub_apply, Int.cast_sub, mul_sub, sum_sub_distrib, hsingle, a]
  unfold lazyLatticeStep lazyLatticeCharacteristic step
  simp only [hplus, hminus]
  have hh (i : Fin d) : Real.cos (a+θ i) + Real.cos (a-θ i) =
      (2 * Real.cos a) * Real.cos (θ i) := by
    rw [Real.cos_add, Real.cos_sub]
    ring
  simp_rw [hh]
  rw [← mul_sum]
  by_cases hd : d = 0
  · simp [hd]
  · have hdc : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    field_simp
    ring


private theorem lazyLatticeStep_exp_coord_le {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hd : 0 < d) (t : ℝ) (i : Fin d) (y x : Lattice d) :
    lazyLatticeStep e (fun z => Real.exp (t*((z i : ℝ)-(y i : ℝ)))) x ≤
      Real.exp (t^2/2) * Real.exp (t*((x i : ℝ)-(y i : ℝ))) := by
  classical
  let f (z : Lattice d) := Real.exp (t*((z i : ℝ)-(y i : ℝ)))
  let C := Real.exp (t^2/2)
  have hC : 1 ≤ C := Real.one_le_exp (by positivity)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs (j : Fin d) :
      f (x + Pi.single j 1) + f (x - Pi.single j 1) ≤ 2 * (C * f x) := by
    by_cases h : i = j
    · subst j
      have hp : f (x+Pi.single i 1) = f x * Real.exp t := by
        simp only [f, Pi.add_apply, Pi.single_eq_same, Int.cast_add, Int.cast_one, ← Real.exp_add]
        congr 1
        ring
      have hm : f (x-Pi.single i 1) = f x * Real.exp (-t) := by
        simp only [f, Pi.sub_apply, Pi.single_eq_same, Int.cast_sub, Int.cast_one, ← Real.exp_add]
        congr 1
        ring
      rw [hp, hm, ← mul_add, show Real.exp t + Real.exp (-t) = 2*Real.cosh t by rw [Real.cosh_eq]; ring]
      calc
        _ ≤ f x * (2*C) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq t) (by norm_num)) (Real.exp_pos _).le
        _ = _ := by ring
    · simp only [f, Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne h, add_zero, sub_zero]
      change f x + f x ≤ 2 * (C * f x)
      nlinarith only [mul_le_mul_of_nonneg_right hC (Real.exp_pos (t*((x i : ℝ)-(y i : ℝ)))).le]
  have hstep : step f x ≤ C*f x := by
    unfold step
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ ∑ _ : Fin d, (2 * (C*f x)) := sum_le_sum fun j _ => hs j
      _ = _ := by simp; ring
  change lazyLatticeStep e f x ≤ C*f x
  unfold lazyLatticeStep
  have hhold : f x ≤ C*f x := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hC (show 0 ≤ f x from (Real.exp_pos _).le)
  nlinarith only [mul_le_mul_of_nonneg_left hhold he, mul_le_mul_of_nonneg_left hstep (sub_nonneg.mpr he')]

/-- The exponential moment estimate for a coordinate of the lazy walk. -/
theorem lazyLatticeTransition_le_exp_coord {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hd : 0 < d) (t : ℝ) (i : Fin d) (n : ℕ) (x y : Lattice d) :
    lazyLatticeTransition e n x y ≤ Real.exp ((n : ℝ)*(t^2/2) + t*((x i : ℝ)-(y i : ℝ))) := by
  let f (z : Lattice d) := Real.exp (t*((z i : ℝ)-(y i : ℝ)))
  induction n generalizing x with
  | zero =>
    change (if x = y then (1 : ℝ) else 0) ≤ _
    split
    · next h => subst x; simp
    · exact (Real.exp_pos _).le
  | succ k ih =>
    rw [lazyLatticeTransition_succ]
    let A := Real.exp ((k : ℝ)*(t^2/2))
    have hb (z : Lattice d) : lazyLatticeTransition e k z y ≤ A*f z := by
      rw [show A*f z = _ from (Real.exp_add _ _).symm]
      exact ih z
    apply (lazyLatticeStep_mono he he' hb x).trans
    calc
      _ = A * lazyLatticeStep e f x := by
        simp only [lazyLatticeStep, step_mul_left]
        ring
      _ ≤ A * (Real.exp (t^2/2) * f x) :=
        mul_le_mul_of_nonneg_left (lazyLatticeStep_exp_coord_le he he' hd t i y x)
          (Real.exp_pos _).le
      _ = _ := by
        dsimp [A, f]
        rw [← Real.exp_add, ← Real.exp_add, Nat.cast_succ]
        congr 1
        ring

/-- Gaussian concentration in the Euclidean displacement, obtained by
applying the coordinate bound to a coordinate with maximal square. -/
theorem lazyLatticeTransition_le_exp_distance {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hd : 0 < d) {n : ℕ} (hn : 0 < n) (x y : Lattice d) :
    lazyLatticeTransition e n x y ≤
      Real.exp (-(latticeDistance x y)^2 / (2*d*(n : ℝ))) := by
  classical
  let v (i : Fin d) := (x i : ℝ)-(y i : ℝ)
  have hne : (univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, hd⟩, mem_univ _⟩
  obtain ⟨i, _, hi⟩ := exists_max_image (univ : Finset (Fin d)) (fun i => v i^2) hne
  have hv : latticeDistance x y ^ 2 ≤ (d : ℝ) * v i ^ 2 := by
    unfold latticeDistance
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    calc
      _ ≤ ∑ _ : Fin d, v i^2 := sum_le_sum fun j hj => hi j hj
      _ = _ := by simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := lazyLatticeTransition_le_exp_coord he he' hd (-v i/(n : ℝ)) i n x y
  apply h.trans
  rw [Real.exp_le_exp]
  change (n : ℝ)*((-v i/(n : ℝ))^2/2) + (-v i/(n : ℝ))*v i ≤ _
  calc
    _ = -(v i)^2/(2*(n : ℝ)) := by field_simp; ring
    _ ≤ _ := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hv (show 0 ≤ 2*(n : ℝ) by positivity)]


/-- The short-time sum in the Green expansion, for times up to the
Euclidean displacement. -/
theorem lazyLatticeTransition_short_sum {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hd : 0 < d) (m : ℕ) {x y : Lattice d} (hxy : x ≠ y)
    (hm : (m : ℝ) ≤ latticeDistance x y) :
    (∑ n ∈ range m, lazyLatticeTransition e n x y) ≤
      (2 * (d : ℝ))^(d+1) * ((d+1).factorial : ℝ) / latticeDistance x y ^ d := by
  let s := latticeDistance x y
  have hs : 0 < s := by
    classical
    unfold s latticeDistance
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hxy (funext h)
    exact Real.sqrt_pos_of_pos (sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hi))⟩)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hstep (n : ℕ) (hn : n ∈ range m) :
      lazyLatticeTransition e n x y ≤ Real.exp (-s/(2*d)) := by
    by_cases hn0 : n = 0
    · subst n
      change (if x = y then (1 : ℝ) else 0) ≤ _
      rw [ite_eq_right hxy]
      exact (Real.exp_pos _).le
    have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
    have hn'' : (n : ℝ) ≤ s := (Nat.cast_le.mpr (mem_range.mp hn).le).trans hm
    apply (lazyLatticeTransition_le_exp_distance he he' hd (Nat.pos_of_ne_zero hn0) x y).trans
    rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hn'' (show 0 ≤ s*(2*d) by positivity)]
  have hz := Real.pow_div_factorial_le_exp (s/(2*d)) (by positivity) (d+1)
  have hden : (0 : ℝ) < ((d+1).factorial : ℝ) := by positivity
  have hpow : s^(d+1) / ((2*(d : ℝ))^(d+1)*((d+1).factorial : ℝ)) ≤ Real.exp (s/(2*d)) := by
    simpa only [div_pow, div_div] using hz
  have hE : Real.exp (-s/(2*d)) ≤
      ((2*(d : ℝ))^(d+1)*((d+1).factorial : ℝ)) / s^(d+1) := by
    rw [neg_div, Real.exp_neg]
    simpa only [inv_div] using inv_anti₀ (by positivity) hpow
  calc
    _ ≤ ∑ _ ∈ range m, Real.exp (-s/(2*d)) := sum_le_sum hstep
    _ = (m : ℝ) * Real.exp (-s/(2*d)) := by simp
    _ ≤ s * Real.exp (-s/(2*d)) := mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
    _ ≤ s * (((2*(d : ℝ))^(d+1)*((d+1).factorial : ℝ)) / s^(d+1)) :=
      mul_le_mul_of_nonneg_left hE hs.le
    _ = _ := by
      change _ = _ / s^d
      rw [pow_succ]
      field_simp
      rw [pow_succ, mul_comm]

theorem lazyLatticeTransition_short_sum_of_cutoff {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hd : 0 < d) (m : ℕ) {x y : Lattice d} (hxy : x ≠ y)
    (hm : (m : ℝ) ≤ 2*latticeDistance x y)
    (hcut : ∀ n : ℕ, n < m → (n : ℝ) ≤ latticeDistance x y) :
    (∑ n ∈ range m, lazyLatticeTransition e n x y) ≤
      2 * ((2 * (d : ℝ))^(d+1) * ((d+1).factorial : ℝ) / latticeDistance x y ^ d) := by
  let s := latticeDistance x y
  have hs : 0 < s := by
    classical
    unfold s latticeDistance
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hxy (funext h)
    exact Real.sqrt_pos_of_pos (sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hi))⟩)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hstep (n : ℕ) (hn : n ∈ range m) :
      lazyLatticeTransition e n x y ≤ Real.exp (-s/(2*d)) := by
    by_cases hn0 : n = 0
    · subst n
      change (if x = y then (1 : ℝ) else 0) ≤ _
      rw [ite_eq_right hxy]
      exact (Real.exp_pos _).le
    have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
    have hn'' : (n : ℝ) ≤ s := hcut n (mem_range.mp hn)
    apply (lazyLatticeTransition_le_exp_distance he he' hd (Nat.pos_of_ne_zero hn0) x y).trans
    rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hn'' (show 0 ≤ s*(2*d) by positivity)]
  have hz := Real.pow_div_factorial_le_exp (s/(2*d)) (by positivity) (d+1)
  have hden : (0 : ℝ) < ((d+1).factorial : ℝ) := by positivity
  have hpow : s^(d+1) / ((2*(d : ℝ))^(d+1)*((d+1).factorial : ℝ)) ≤ Real.exp (s/(2*d)) := by
    simpa only [div_pow, div_div] using hz
  have hE : Real.exp (-s/(2*d)) ≤
      ((2*(d : ℝ))^(d+1)*((d+1).factorial : ℝ)) / s^(d+1) := by
    rw [neg_div, Real.exp_neg]
    simpa only [inv_div] using inv_anti₀ (by positivity) hpow
  calc
    _ ≤ ∑ _ ∈ range m, Real.exp (-s/(2*d)) := sum_le_sum hstep
    _ = (m : ℝ) * Real.exp (-s/(2*d)) := by simp
    _ ≤ (2*s) * Real.exp (-s/(2*d)) := mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
    _ ≤ (2*s) * (((2*(d : ℝ))^(d+1)*((d+1).factorial : ℝ)) / s^(d+1)) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by
      change _ = 2 * (_ / s^d)
      rw [pow_succ]
      field_simp
      rw [pow_succ]; ring

end ZeroAverageGFF
