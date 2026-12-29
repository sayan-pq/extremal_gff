module
public import ZeroAverageGFF.GreenEquation

/-! # Strict positivity of the torus kernel at positive times -/

@[expose] public section
noncomputable section
open Finset

namespace ZeroAverageGFF
variable {d : ℕ} {n : ℕ+}

theorem transition_succ_pos_of_positiveStep (hd : 0 < d) {x z y : Torus d n}
    (h : positiveStep x z) {k : ℕ} (hk : 0 < transition k z y) :
    0 < transition (k+1) x y := by
  obtain ⟨i, rfl⟩ := h
  rw [transition_succ]
  unfold step
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply div_pos _ (by positivity)
  exact sum_pos' (fun j _ => add_nonneg (transition_nonneg _ _ _) (transition_nonneg _ _ _))
    ⟨i, mem_univ _, add_pos_of_pos_of_nonneg hk (transition_nonneg _ _ _)⟩

theorem exists_transition_pos (hd : 0 < d) (x y : Torus d n) :
    ∃ k, 0 < transition k x y := by
  have h := torus_positiveStep_connected x y
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, by simp⟩
  | head h _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k+1, transition_succ_pos_of_positiveStep hd h hk⟩

theorem heatKernel_pos (hd : 0 < d) {t : ℝ} (ht : 0 < t) (x y : Torus d n) :
    0 < heatKernel t x y := by
  obtain ⟨k, hk⟩ := exists_transition_pos hd x y
  exact (heatKernel_summable t x y).tsum_pos
    (fun i => mul_nonneg (by positivity) (transition_nonneg i x y)) k
    (mul_pos (by positivity) hk)

theorem heatKernel_uniform_minorization (hd : 0 < d) {t : ℝ} (ht : 0 < t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : Torus d n, ε ≤ heatKernel t x y := by
  classical
  let S := (univ : Finset (Torus d n × Torus d n))
  let f := fun p : Torus d n × Torus d n => heatKernel t p.1 p.2
  have hs : S.Nonempty := univ_nonempty
  refine ⟨S.inf' hs f, (lt_inf'_iff _).mpr (fun p _ => heatKernel_pos hd ht p.1 p.2),
    fun x y => inf'_le f (show (x,y) ∈ S from mem_univ _)⟩


/-- On functions with zero total mass, the kernel contracts the uniform bound
by the mass left after removing a common lower bound from the row. -/
theorem heatKernel_contract (hd : 0 < d) {t : ℝ} {ε M : ℝ}
    (hl : ∀ x y : Torus d n, ε ≤ heatKernel t x y)
    (f : Torus d n → ℝ) (hzero : ∑ z, f z = 0) (hf : ∀ z, |f z| ≤ M)
    (x : Torus d n) :
    |∑ z : Torus d n, heatKernel t x z * f z| ≤
      (1 - (Fintype.card (Torus d n) : ℝ) * ε) * M := by
  have hsum : (∑ z : Torus d n, (heatKernel t x z - ε) * f z) =
      ∑ z : Torus d n, heatKernel t x z * f z := by
    simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, hzero, mul_zero, sub_zero]
  rw [← hsum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ z : Torus d n, (heatKernel t x z - ε) * M := by
      apply sum_le_sum
      intro z _
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hl x z))]
      exact mul_le_mul_of_nonneg_left (hf z) (sub_nonneg.mpr (hl x z))
    _ = _ := by
      rw [← sum_mul, sum_sub_distrib, heatKernel_row_sum hd]
      simp

theorem heatKernel_preserves_zero_sum (hd : 0 < d) (t : ℝ) (f : Torus d n → ℝ)
    (hf : ∑ z, f z = 0) :
    ∑ x, ∑ z, heatKernel t x z * f z = 0 := by
  rw [sum_comm]
  simp_rw [← sum_mul, heatKernel_column_sum hd, one_mul]
  exact hf

end ZeroAverageGFF
