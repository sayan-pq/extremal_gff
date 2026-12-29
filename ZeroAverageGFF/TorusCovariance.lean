module
public import ZeroAverageGFF.HeatSemigroup
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Symmetry and positive semidefiniteness of the torus Green kernel -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Set

namespace ZeroAverageGFF
variable {d : ℕ} {n : ℕ+}

theorem transition_neg_of_walk {R : Type} [AddCommGroup R] [One R] [DecidableEq R]
    (k : ℕ) (x y : Fin d → R) : transition k (-x) (-y) = transition k x y := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [transition_succ, transition_succ]
    unfold step
    congr 1
    apply sum_congr rfl
    intro i _
    have h₁ : -x + Pi.single i 1 = -(x - Pi.single i 1) := by abel
    have h₂ : -x - Pi.single i 1 = -(x + Pi.single i 1) := by abel
    simp only [h₁, h₂, ih, add_comm]

theorem transition_symm {R : Type} [AddCommGroup R] [One R] [DecidableEq R]
    (k : ℕ) (x y : Fin d → R) : transition k x y = transition k y x := by
  calc
    _ = transition k 0 (y-x) := by
      simpa only [zero_add, sub_add_cancel] using transition_translate k 0 (y-x) x
    _ = transition k 0 (x-y) := by
      simpa only [neg_zero, neg_sub] using (transition_neg_of_walk k 0 (x-y))
    _ = _ := by
      simpa only [zero_add, sub_add_cancel] using (transition_translate k 0 (x-y) y).symm

theorem heatKernel_symm (t : ℝ) (x y : Torus d n) :
    heatKernel t x y = heatKernel t y x := by
  unfold heatKernel
  exact tsum_congr fun k => congrArg (_ * ·) (transition_symm k x y)

theorem torusGreen_symm (x y : Torus d n) : torusGreen x y = torusGreen y x := by
  unfold torusGreen
  simp_rw [heatKernel_symm _ x y]

def centeredKernel (t : ℝ) (x y : Torus d n) :=
  heatKernel t x y - 1 / ((n : ℕ) : ℝ)^d

private theorem centeredKernel_square (hd : 0 < d) (t : ℝ) (x y : Torus d n) :
    centeredKernel t x y =
      ∑ z, centeredKernel (t/2) z x * centeredKernel (t/2) z y := by
  let c := 1 / ((n : ℕ) : ℝ)^d
  have hcard : (Fintype.card (Torus d n) : ℝ) * c = 1 := by
    have h : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
    unfold c
    simp only [Fintype.card_pi_const, ZMod.card, Nat.cast_pow]
    field_simp
  have hs : (∑ z, heatKernel (t/2) z x * heatKernel (t/2) z y) = heatKernel t x y := by
    simp_rw [heatKernel_symm _ _ x]
    rw [← heatKernel_semigroup, show t/2+t/2=t by ring]
  change heatKernel t x y - c = ∑ z, (heatKernel (t/2) z x - c) * (heatKernel (t/2) z y - c)
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum,
    heatKernel_column_sum hd, hs, sum_const, card_univ, nsmul_eq_mul, one_mul, mul_one]
  nlinarith only [congrArg (· * c) hcard]

theorem centeredKernel_quadratic_nonneg (hd : 0 < d) (t : ℝ) (a : Torus d n → ℝ) :
    0 ≤ ∑ x, ∑ y, a x * centeredKernel t x y * a y := by
  simp_rw [centeredKernel_square hd t, mul_sum, sum_mul]
  rw [show (∑ x, ∑ y, ∑ z, a x * (centeredKernel (t/2) z x *
      centeredKernel (t/2) z y) * a y) =
      ∑ z, ∑ x, ∑ y, a x * (centeredKernel (t/2) z x *
        centeredKernel (t/2) z y) * a y by
    conv_lhs =>
      enter [2, x]
      rw [sum_comm]
    exact sum_comm]
  apply sum_nonneg
  intro z _
  rw [show (∑ x, ∑ y, a x * (centeredKernel (t/2) z x * centeredKernel (t/2) z y) * a y) =
      (∑ x, a x * centeredKernel (t/2) z x)^2 by
    rw [pow_two, sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    ring]
  positivity

theorem torusGreen_quadratic_nonneg (hd : 3 ≤ d) (a : Torus d n → ℝ) :
    0 ≤ ∑ x, ∑ y, a x * torusGreen x y * a y := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hi (x y : Torus d n) : Integrable (fun t => a x * centeredKernel t x y * a y) μ :=
    ((torusHeatRelaxation d hd n x y).1.const_mul (a x)).mul_const (a y)
  have he : (∫ t, (∑ x, ∑ y, a x * centeredKernel t x y * a y) ∂μ) =
      ∑ x, ∑ y, a x * torusGreen x y * a y := by
    rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hi x y)]
    simp_rw [integral_finsetSum _ (fun y _ => hi _ y), integral_mul_const, integral_const_mul]
    rfl
  rw [← he]
  exact integral_nonneg (centeredKernel_quadratic_nonneg (by omega) · a)

theorem torusGreen_posSemidef (hd : 3 ≤ d) :
    Matrix.PosSemidef ((fun x y : Torus d n => torusGreen x y) : Matrix (Torus d n) (Torus d n) ℝ) := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨?_, fun a => ?_⟩
  · ext x y
    exact torusGreen_symm y x
  · simpa [dotProduct, Matrix.mulVec, mul_sum, mul_assoc] using
      torusGreen_quadratic_nonneg hd a

end ZeroAverageGFF
