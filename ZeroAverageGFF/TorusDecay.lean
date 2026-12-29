module
public import ZeroAverageGFF.TorusLiftBounds
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The off-diagonal torus Green bound -/

@[expose] public section
noncomputable section
open Finset

namespace ZeroAverageGFF

private theorem torus_decay_of_side_ge_three (d : ℕ) (hd : 3 ≤ d) :
    ∃ C B : ℝ, 0 < B ∧ 0 < C ∧ ∀ (n : ℕ+) (_hn : 3 ≤ (n : ℕ)) (x y : Torus d n), x ≠ y →
      let r := ((n : ℕ) : ℝ)
      |torusGreen x y| ≤ C * Real.log r ^ (3*(d : ℝ)/2) / torusDistance x y^(d-2) +
        B * r * (r*Real.log r)^(d+1) * Real.exp (-(1/(2*(d : ℝ))) * Real.log r^2) := by
  obtain ⟨C₀,hC₀,hgreen⟩ := torusGreen_near_far hd
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  let a : ℝ := (d : ℝ)^2/8
  let B₀ := Real.exp 1*a+1
  let A := (2*Real.sqrt B₀+5)^d
  let B := (2*B₀+5)^d*B₀
  let E := (2*a+(d : ℝ)/8)*(d : ℝ)^(d-2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨A*C₀+E, B, hB, by positivity, ?_⟩
  intro n hn x y hxy
  dsimp only
  let r : ℝ := (n : ℕ)
  let L := Real.log r
  let V := r^d
  let gap := 8/(d*r^2)
  let T := Real.log V/gap
  let K := ⌈Real.exp 1*T⌉₊
  let R := Real.sqrt (K : ℝ)*L
  let D := torusDistance x y
  let p := (3*(d : ℝ)/2)
  have hr : 3 ≤ r := by dsimp [r]; exact_mod_cast hn
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hL : 1 ≤ L := by
    apply (Real.le_log_iff_exp_le hr0).mpr
    exact Real.exp_one_lt_three.le.trans hr
  have hL0 : 0 < L := by linarith
  have hV : 0 < V := by dsimp [V]; positivity
  have hg : 0 < gap := by dsimp [gap]; positivity
  have hT : T = a*r^2*L := by
    unfold T V gap a L
    rw [Real.log_pow]
    field_simp
  have hT0 : 0 < T := by rw [hT]; positivity
  have hcut : Real.exp 1*T ≤ (K : ℝ) := Nat.le_ceil _
  have hK0 : (0 : ℝ) < K := (mul_pos (Real.exp_pos _) hT0).trans_le hcut
  have hK : 0 < K := by exact_mod_cast hK0
  have hR : 0 < R := by dsimp [R]; positivity
  have hK' : (K : ℝ) ≤ B₀*r^2*L := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ Real.exp 1*T by positivity)
    change (K : ℝ) < _ at hceil
    have hb : 1 ≤ r^2*L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr1) hL
    rw [hT] at hceil
    dsimp [B₀]
    nlinarith only [hceil, hb]
  have hD : 0 < D := torusDistance_pos hxy
  have hDL : D ≤ (d : ℝ)*r := torusDistance_le_side_mul_dimension x y
  have hLpow : L ≤ L^p := by
    calc
      L = L^(1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (show 1 ≤ p by dsimp [p]; linarith only [hd'])
  have hroot : Real.sqrt (K : ℝ) ≤ Real.sqrt B₀*r*Real.sqrt L := by
    apply (Real.sqrt_le_sqrt hK').trans_eq
    rw [Real.sqrt_mul (mul_nonneg hB₀.le (sq_nonneg r)), Real.sqrt_mul hB₀.le, Real.sqrt_sq hr0.le]
  have hL32 : Real.sqrt L * L = L^(3/2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    simpa only [Real.rpow_one, show (1/2 : ℝ)+1 = 3/2 by norm_num] using
      (Real.rpow_add hL0 (1/2) 1).symm
  have hL32' : 1 ≤ L^(3/2 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hnear : (2*R/r+5)^d * (C₀/D^(d-2)) ≤ A*C₀*L^p/D^(d-2) := by
    have hrr : R/r ≤ Real.sqrt B₀ * L^(3/2 : ℝ) := by
      apply (div_le_iff₀ hr0).mpr
      have hh := mul_le_mul_of_nonneg_right hroot hL0.le
      dsimp [R]
      rw [← hL32]
      nlinarith only [hh]
    have hbase : 2*R/r+5 ≤ (2*Real.sqrt B₀+5)*L^(3/2 : ℝ) := by
      rw [mul_div_assoc]
      nlinarith only [hrr, mul_le_mul_of_nonneg_left hL32' (show 0 ≤ (5 : ℝ) by norm_num)]
    calc
      _ ≤ ((2*Real.sqrt B₀+5)*L^(3/2 : ℝ))^d*(C₀/D^(d-2)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase _) (by positivity)
      _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast (L^(3/2 : ℝ)), ← Real.rpow_mul hL0.le,
          show (3/2 : ℝ)*(d : ℝ) = p by dsimp [p]; ring]
        dsimp [A]
        ring
  have hfar : (2*(K : ℝ)/r+5)^d*((K : ℝ)*Real.exp (-R^2/(2*d*(K : ℝ)))) ≤
      B*r*(r*L)^(d+1)*Real.exp (-(1/(2*(d : ℝ)))*L^2) := by
    have hKbase : 2*(K : ℝ)/r+5 ≤ (2*B₀+5)*(r*L) := by
      have hkdiv := div_le_div_of_nonneg_right hK' hr0.le
      have hrl : 1 ≤ r*L := one_le_mul_of_one_le_of_one_le hr1 hL
      rw [show B₀*r^2*L/r = B₀*(r*L) by field_simp] at hkdiv
      rw [mul_div_assoc]
      nlinarith only [hkdiv, hrl]
    have he : -R^2/(2*d*(K : ℝ)) = -(1/(2*(d : ℝ)))*L^2 := by
      dsimp [R]
      rw [mul_pow, Real.sq_sqrt hK0.le]
      field_simp
    rw [he]
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hKbase _)
      (mul_le_mul_of_nonneg_right hK' (by positivity)) (by positivity) (by positivity)).trans_eq
    dsimp [B]
    rw [mul_pow, pow_succ]
    ring
  have hTL : (d : ℝ)*L ≤ T := by
    rw [hT]
    have hrd : 1 ≤ (d : ℝ)*r^2/8 := by
      have hr2 : 9 ≤ r^2 := by nlinarith
      have hh := mul_le_mul hr hr2 (by positivity) (by positivity : (0 : ℝ) ≤ r)
      nlinarith only [hr2, mul_le_mul_of_nonneg_right hd' (sq_nonneg r)]
    have hh := mul_le_mul_of_nonneg_right hrd (show 0 ≤ (d : ℝ)*L by positivity)
    dsimp [a]
    nlinarith only [hh]
  have hex : Real.exp (-T) ≤ 1/V := by
    rw [one_div, ← Real.exp_log hV, ← Real.exp_neg, Real.exp_le_exp]
    unfold V
    rw [Real.log_pow]
    linarith only [hTL]
  have hsmall : T*Real.exp (-T)+T/V+1/(gap*V) ≤ E*L^p/D^(d-2) := by
    have hrpow : V = r^(d-2)*r^2 := by
      unfold V
      rw [← pow_add, show d-2+2 = d by omega]
    have h₁ : T/V = a*L/r^(d-2) := by rw [hT, hrpow]; field_simp
    have h₂ : 1/(gap*V) = ((d : ℝ)/8)/r^(d-2) := by
      rw [hrpow]
      dsimp [gap]
      field_simp
    have ht : 0 ≤ T := hT0.le
    have hterm : T*Real.exp (-T) ≤ T/V :=
      (mul_le_mul_of_nonneg_left hex ht).trans_eq (by ring)
    have hsum : T*Real.exp (-T)+T/V+1/(gap*V) ≤ (2*a*L+(d : ℝ)/8)/r^(d-2) := by
      rw [h₂]
      linarith only [hterm, h₁, show (2*a*L+(d : ℝ)/8)/r^(d-2) =
        2*(a*L/r^(d-2))+((d : ℝ)/8)/r^(d-2) by ring]
    have hnum : 2*a*L+(d : ℝ)/8 ≤ (2*a+(d : ℝ)/8)*L^p := by
      nlinarith only [mul_le_mul_of_nonneg_left hLpow (show 0 ≤ 2*a by positivity),
        mul_le_mul_of_nonneg_left (hL.trans hLpow) (show 0 ≤ (d : ℝ)/8 by positivity)]
    have hD' : D/(d : ℝ) ≤ r := (div_le_iff₀ hd0).mpr (by simpa only [mul_comm] using hDL)
    calc
      _ ≤ _ := hsum
      _ ≤ ((2*a+(d : ℝ)/8)*L^p)/(D/(d : ℝ))^(d-2) :=
        (div_le_div_of_nonneg_right hnum (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ (by positivity) hD' _))
      _ = _ := by
        rw [div_pow, div_div_eq_mul_div]
        dsimp [E]
        ring
  have h := hgreen n x y hxy K hK R hR hcut
  change |torusGreen x y| ≤ (A*C₀+E)*L^p/D^(d-2) +
    B*r*(r*L)^(d+1)*Real.exp (-(1/(2*(d : ℝ)))*L^2)
  change |torusGreen x y| ≤ (2*R/r+5)^d*(C₀/D^(d-2)) +
    (2*(K : ℝ)/r+5)^d*((K : ℝ)*Real.exp (-R^2/(2*d*(K : ℝ)))) +
      T*Real.exp (-T)+T/V+1/(gap*V) at h
  linarith only [h,hnear,hfar,hsmall, show (A*C₀+E)*L^p/D^(d-2) =
    A*C₀*L^p/D^(d-2)+E*L^p/D^(d-2) by ring]


/-- Lemma 2.7, including the finite small-side cases. -/
theorem lemma_2_7 : Lemma27 := by
  intro d hd
  classical
  obtain ⟨C, B, hB, hC, hdecay⟩ := torus_decay_of_side_ge_three d hd
  let c := 1/(2*(d : ℝ))
  let q := 2*(2*Real.log 2)^(d+1)*Real.exp (-c*Real.log 2^2)
  let M := ∑ p : Torus d 2 × Torus d 2, |torusGreen p.1 p.2|
  have hc : 0 < c := by dsimp [c]; positivity
  have hq : 0 < q := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [q]
    positivity
  have hM : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C, B+M/q, c, hC, by positivity, hc, ?_⟩
  intro n x y hxy
  by_cases hn : 3 ≤ (n : ℕ)
  · apply (hdecay n hn x y hxy).trans
    have hn' : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
    have hL := Real.log_nonneg hn'
    apply add_le_add_right
    have hb : B ≤ B+M/q := le_add_of_nonneg_right (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (show 0 ≤ ((n : ℕ) : ℝ) by positivity))
        (show 0 ≤ (((n : ℕ) : ℝ)*Real.log ((n : ℕ) : ℝ))^(d+1) by positivity))
      (Real.exp_pos _).le
  · have hcase : n = 1 ∨ n = 2 := by
      have hn0 := n.pos
      rcases (show (n : ℕ) = 1 ∨ (n : ℕ) = 2 by omega) with h | h
      · exact Or.inl (PNat.coe_injective h)
      · exact Or.inr (PNat.coe_injective h)
    rcases hcase with rfl | rfl
    · let : Subsingleton (ZMod (1 : ℕ+)) := inferInstanceAs (Subsingleton (ZMod 1))
      exact (hxy (Subsingleton.elim x y)).elim
    · have hm : |torusGreen x y| ≤ M :=
        single_le_sum (f := fun p : Torus d 2 × Torus d 2 => |torusGreen p.1 p.2|)
          (fun _ _ => abs_nonneg _) (mem_univ (x,y))
      change |torusGreen x y| ≤ C*Real.log 2^(3*(d : ℝ)/2)/torusDistance x y^(d-2) +
        (B+M/q)*2*(2*Real.log 2)^(d+1)*Real.exp (-c*Real.log 2^2)
      have he : (B+M/q)*2*(2*Real.log 2)^(d+1)*Real.exp (-c*Real.log 2^2) =
          (B+M/q)*q := by dsimp [q]; ring
      rw [he, add_mul, div_mul_cancel₀ _ hq.ne']
      have hL : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hD := torusDistance_pos hxy
      have hfirst : 0 ≤ C*Real.log 2^(3*(d : ℝ)/2)/torusDistance x y^(d-2) := by positivity
      linarith only [hm, hfirst, mul_nonneg hB.le hq.le]

end ZeroAverageGFF
