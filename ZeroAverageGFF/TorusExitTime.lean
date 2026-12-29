module
public import ZeroAverageGFF.DiagonalRate

/-! # Finite mean exit time on the discrete torus -/

@[expose] public section
noncomputable section
open Set Finset

namespace ZeroAverageGFF
variable {d : ℕ} {n : ℕ+}

def positiveStep (x y : Torus d n) : Prop :=
  ∃ i : Fin d, y = x + Pi.single i 1

private theorem reach_nsmul_single (x : Torus d n) (i : Fin d) (k : ℕ) :
    Relation.ReflTransGen positiveStep x (x + k • Pi.single i 1) := by
  induction k with
  | zero => simp; exact .refl
  | succ k ih =>
    rw [succ_nsmul, ← add_assoc]
    exact ih.tail ⟨i, rfl⟩

theorem torus_positiveStep_connected (x y : Torus d n) :
    Relation.ReflTransGen positiveStep x y := by
  let v := y - x
  have h (s : Finset (Fin d)) :
      Relation.ReflTransGen positiveStep x (x + ∑ i ∈ s, (v i).val • Pi.single i 1) := by
    induction s using Finset.cons_induction_on with
    | empty => simp; exact .refl
    | cons i s hi ih =>
      rw [sum_cons, add_comm ((v i).val • Pi.single i 1), ← add_assoc]
      exact ih.trans (reach_nsmul_single _ i _)
  have hv : ∑ i : Fin d, (v i).val • Pi.single i (1 : ZMod n) = v := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    rw [show (∑ i : Fin d, (v i).val • (if j = i then (1 : ZMod n) else 0)) =
        ∑ i : Fin d, if i = j then ((v i).val : ZMod n) else 0 from
      sum_congr rfl fun i _ => by
        by_cases h : i = j
        · subst i
          simp
        · simp [h, Ne.symm h]]
    simp
  simpa only [hv, v, add_sub_cancel] using h (univ : Finset (Fin d))

private theorem torus_step_one (hd : 0 < d) :
    (step (fun _ : Torus d n => (1 : ℝ))) = fun _ => 1 := by
  funext x
  have h : (0 : ℝ) < d := by exact_mod_cast hd
  simp [step, ← two_mul, mul_comm (d : ℝ) 2, h.ne']

private theorem step_lt_one_of_neighbor (hd : 0 < d) {f : Torus d n → ℝ}
    (hf : f ≤ 1) {x y : Torus d n} (he : positiveStep x y) (hy : f y < 1) :
    step f x < 1 := by
  obtain ⟨i, rfl⟩ := he
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← congrFun (torus_step_one (n := n) hd) x]
  unfold step
  apply div_lt_div_of_pos_right _ (by positivity)
  apply sum_lt_sum
  · exact fun j _ => add_le_add (hf (x + Pi.single j 1)) (hf (x - Pi.single j 1))
  · exact ⟨i, mem_univ _, add_lt_add_of_lt_of_le hy (hf (x - Pi.single i 1))⟩

theorem summable_torus_exit (hd : 0 < d) (V : Set (Torus d n)) (hV : V ⊂ univ)
    (x : Torus d n) :
    Summable (fun k : ℕ => (killedStep V)^[k] (V.indicator (fun _ => 1)) x) := by
  classical
  let s := fun k : ℕ => (killedStep V)^[k] (fun _ => (1 : ℝ))
  have hbase : s 1 ≤ s 0 := (killedStep_one_le V).trans (indicator_le_self' (fun _ _ => zero_le_one))
  have hanti : Antitone s := antitone_nat_of_succ_le fun k => by
    rw [show s (k+1) = (killedStep V)^[k] (s 1) from Function.iterate_succ_apply ..]
    exact killedIterate_mono V k hbase
  have hle (k) : s k ≤ 1 := hanti (Nat.zero_le k)
  obtain ⟨y, _, hy⟩ := Set.exists_of_ssubset hV
  have earlier {v w : Torus d n} (hvw : positiveStep v w) :
      (∃ k, s k w < 1) → ∃ k, s k v < 1 := by
    rintro ⟨k, hk⟩
    refine ⟨k+1, ?_⟩
    change (killedStep V)^[k+1] (fun _ => 1) v < 1
    rw [Function.iterate_succ_apply']
    by_cases hv : v ∈ V
    · rw [killedStep, indicator_of_mem hv]
      exact step_lt_one_of_neighbor hd (hle k) hvw hk
    · rw [killedStep, indicator_of_notMem hv]
      exact zero_lt_one
  have hit (z : Torus d n) : ∃ k, s k z < 1 := by
    have hpath := torus_positiveStep_connected z y
    induction hpath using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨1, by simp [s, killedStep, hy]⟩
    | head huv _ ih => exact earlier huv ih
  choose k hk using hit
  let N := ∑ z : Torus d n, k z
  have hstrict (z) : s N z < 1 :=
    (hanti (single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ z)) z).trans_lt (hk z)
  let c := Finset.univ.inf' Finset.univ_nonempty (fun z : Torus d n => 1 - s N z)
  have hc : 0 < c := (Finset.lt_inf'_iff _).mpr (fun z _ => sub_pos.mpr (hstrict z))
  let H := fun z : Torus d n => ∑ i ∈ range N, s i z
  apply summable_occupation_one_of_drift V H (fun z =>
    sum_nonneg fun i _ => killed_iterate_nonneg V _ (fun _ => zero_le_one) i z) hc _ x
  intro z
  have hcz : c ≤ 1 - s N z := Finset.inf'_le _ (mem_univ z)
  have hadd : H z + s N z = killedStep V H z + 1 := by
    unfold H
    rw [killedStep_sum, ← sum_range_succ, sum_range_succ']
    congr 1
    · apply sum_congr rfl
      intro i _
      exact congrFun (Function.iterate_succ_apply' _ _ _) z
  have hci : V.indicator (fun _ => c) z ≤ c := by
    by_cases hz : z ∈ V <;> simp [hz, hc.le]
  linarith

end ZeroAverageGFF
