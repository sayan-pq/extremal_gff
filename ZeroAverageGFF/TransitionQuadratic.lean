module
public import ZeroAverageGFF.GaussianExtension

/-! # Nonnegative paired transition quadratic forms -/

@[expose] public section
noncomputable section
open Finset

namespace ZeroAverageGFF
variable {d : ℕ} {n : ℕ+}

private theorem step_mul_const (c : ℝ) (f : Torus d n → ℝ) (x : Torus d n) :
    step (fun z => f z * c) x = step f x * c := by
  unfold step
  simp_rw [← add_mul, ← sum_mul, div_mul_eq_mul_div]

theorem iterate_step_kernel (k : ℕ) (f : Torus d n → ℝ) (x : Torus d n) :
    step^[k] f x = ∑ y, transition k x y * f y := by
  classical
  induction k generalizing x with
  | zero =>
    change f x = ∑ y, transition 0 x y * f y
    simp only [transition_zero, ite_mul, one_mul, zero_mul]
    simp only [sum_ite_eq, mem_univ, ite_true]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hh : (step^[k] f) = fun z => ∑ y, transition k z y * f y := funext ih
    rw [hh, step_sum]
    exact sum_congr rfl fun y _ => (step_mul_const (f y) (fun z => transition k z y) x).trans
      (congrArg (· * f y) (transition_succ k x y).symm)

private def pairing (f g : Torus d n → ℝ) : ℝ := ∑ x, f x * g x

private theorem pairing_iterate_step (k : ℕ) (f g : Torus d n → ℝ) :
    pairing f (step^[k] g) = pairing (step^[k] f) g := by
  unfold pairing
  simp_rw [iterate_step_kernel, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [transition_symm k y x]
  ring

private theorem pairing_step_lower (hd : 0 < d) (f : Torus d n → ℝ) :
    -pairing f f ≤ pairing f (step f) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hp (i : Fin d) :
      -(∑ x, f x * f x) ≤ ∑ x, f x * f (x + Pi.single i 1) := by
    have h := sum_le_sum (s := (univ : Finset (Torus d n))) fun x _ =>
      show -(f x ^ 2 + f (x + Pi.single i 1)^2) ≤ 2 * (f x * f (x + Pi.single i 1)) by
        nlinarith [sq_nonneg (f x + f (x + Pi.single i 1))]
    have he : (∑ x : Torus d n, f (x + Pi.single i 1)^2) = ∑ x, f x^2 :=
      by simpa only [Equiv.coe_addRight] using Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : ZMod n) : Torus d n)) (fun x => f x^2)
    rw [sum_neg_distrib, sum_add_distrib, ← mul_sum, he] at h
    simpa only [pow_two] using (show -(∑ x : Torus d n, f x ^ 2) ≤ _ by linarith only [h])
  have hm (i : Fin d) :
      -(∑ x, f x * f x) ≤ ∑ x, f x * f (x - Pi.single i 1) := by
    have h := sum_le_sum (s := (univ : Finset (Torus d n))) fun x _ =>
      show -(f x ^ 2 + f (x - Pi.single i 1)^2) ≤ 2 * (f x * f (x - Pi.single i 1)) by
        nlinarith [sq_nonneg (f x + f (x - Pi.single i 1))]
    have he : (∑ x : Torus d n, f (x - Pi.single i 1)^2) = ∑ x, f x^2 :=
      by simpa only [Equiv.subRight_apply] using Equiv.sum_comp (Equiv.subRight (Pi.single i (1 : ZMod n) : Torus d n)) (fun x => f x^2)
    rw [sum_neg_distrib, sum_add_distrib, ← mul_sum, he] at h
    simpa only [pow_two] using (show -(∑ x : Torus d n, f x ^ 2) ≤ _ by linarith only [h])
  unfold pairing step
  simp_rw [← mul_div_assoc, mul_sum, mul_add, ← sum_div]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [sum_comm]
  have h := sum_le_sum (s := (univ : Finset (Fin d))) fun i _ => add_le_add (hp i) (hm i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_add_distrib] at h
  linarith only [h]

theorem torus_paired_transition_nonneg (hd : 0 < d) (k : ℕ) (f : Torus d n → ℝ) :
    0 ≤ ∑ x, ∑ y, f x * (transition (k+k) x y + transition (k+k+1) x y) * f y := by
  have he : (∑ x : Torus d n, ∑ y, f x * (transition (k+k) x y + transition (k+k+1) x y) * f y) =
      pairing f (step^[k+k] f) + pairing f (step^[k+k+1] f) := by
    unfold pairing
    simp_rw [iterate_step_kernel, mul_sum, mul_add, add_mul, sum_add_distrib, mul_assoc]
  have h₁ : pairing f (step^[k+k] f) = pairing (step^[k] f) (step^[k] f) := by
    rw [Function.iterate_add_apply]
    exact pairing_iterate_step k _ _
  have h₂ : pairing f (step^[k+k+1] f) = pairing (step^[k] f) (step (step^[k] f)) := by
    rw [show k+k+1 = k+(k+1) by omega, Function.iterate_add_apply]
    exact (pairing_iterate_step k _ _).trans (congrArg (pairing (step^[k] f))
      (Function.iterate_succ_apply' _ _ _))
  rw [he, h₁, h₂]
  linarith only [pairing_step_lower hd (step^[k] f)]


theorem torus_paired_transition_posSemidef (hd : 0 < d) (k : ℕ) :
    Matrix.PosSemidef ((fun x y : Torus d n =>
      transition (k+k) x y + transition (k+k+1) x y) : Matrix (Torus d n) (Torus d n) ℝ) := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨?_, fun f => ?_⟩
  · ext x y
    change transition (k+k) y x + transition (k+k+1) y x = _
    rw [transition_symm (k+k) y x, transition_symm (k+k+1) y x]
  · simpa [dotProduct, Matrix.mulVec, mul_sum, mul_assoc] using torus_paired_transition_nonneg hd k f

end ZeroAverageGFF
