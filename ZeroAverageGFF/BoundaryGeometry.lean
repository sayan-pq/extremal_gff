module
public import ZeroAverageGFF.Estimates
public import Mathlib.Logic.Equiv.Prod

/-! # Counting the sites outside the coupling region -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace ZeroAverageGFF
variable {d : ℕ} {n : ℕ+}

def boundarySites (d : ℕ) (n : ℕ+) : Finset (Torus d n) :=
  univ.filter fun x => ¬ interior x

@[simp] theorem mem_boundarySites (x : Torus d n) :
    x ∈ boundarySites d n ↔ ¬ interior x := by simp [boundarySites]

theorem side_one_le (n : ℕ+) : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by
  exact_mod_cast n.pos

/-- Count one boundary strip. The two cases use the coordinate and its reflection.
The added 1 in the bound accounts for rounding at both endpoints. -/
theorem strip_card (n : ℕ+) (b : ℝ) (hb : 1 ≤ b) :
    let S := univ.filter (fun v : ZMod n => (v.val : ℝ) ≤ b ∨ ((n : ℕ) : ℝ) - b < v.val)
    (S.card : ℝ) ≤ 4 * b := by
  let A := univ.filter (fun v : ZMod n => (v.val : ℝ) ≤ b)
  let B := univ.filter (fun v : ZMod n => ((n : ℕ) : ℝ) - b < v.val)
  let N := ⌊b⌋₊ + 1
  have hA : A.card ≤ N := by
    rw [← card_range N]
    apply card_le_card_of_injOn ZMod.val _ (ZMod.val_injective _).injOn
    intro v hv
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (mem_filter.mp hv).2))
  have hB : B.card ≤ N := by
    rw [← card_range N]
    apply card_le_card_of_injOn (fun v : ZMod n => (n : ℕ) - v.val)
    · intro v hv
      have h := (mem_filter.mp hv).2
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      rw [Nat.cast_sub v.val_lt.le]
      linarith
    · intro x _ y _ he
      apply ZMod.val_injective
      have hx := x.val_lt
      have hy := y.val_lt
      dsimp only at he
      omega
  have hS : (univ.filter (fun v : ZMod n =>
      (v.val : ℝ) ≤ b ∨ ((n : ℕ) : ℝ) - b < v.val)) = A ∪ B := by
    ext
    simp [A, B]
  dsimp only
  rw [hS]
  have h := (card_union_le A B).trans (Nat.add_le_add hA hB)
  have h' : ((A ∪ B).card : ℝ) ≤ (⌊b⌋₊ : ℝ) + 1 + ((⌊b⌋₊ : ℝ) + 1) := by exact_mod_cast h
  linarith [Nat.floor_le (show 0 ≤ b by linarith)]

theorem sites_in_strip (S : Finset (ZMod n)) (i : Fin d) :
    (univ.filter (fun x : Torus d n => x i ∈ S)).card ≤ S.card * (n : ℕ)^(d-1) := by
  let T := (univ : Finset ({j : Fin d // j ≠ i} → ZMod n))
  have hT : T.card = (n : ℕ) ^ (d-1) := by
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl (fun j => j = i)]
    simp
  rw [← hT, ← card_product]
  apply card_le_card_of_injOn (Equiv.funSplitAt i (ZMod n)) _ (Equiv.funSplitAt i (ZMod n)).injective.injOn
  intro x hx
  exact mem_product.mpr ⟨(mem_filter.mp hx).2, mem_univ _⟩

theorem boundary_card (d : ℕ) (n : ℕ+) :
    ((boundarySites d n).card : ℝ) ≤
      d * (4 * ((n : ℕ) : ℝ) ^ (3/4 : ℝ)) * ((n : ℕ) : ℝ)^(d-1) := by
  let r := ((n : ℕ) : ℝ)
  let b := r ^ (3/4 : ℝ)
  let S := univ.filter (fun v : ZMod n => (v.val : ℝ) ≤ b ∨ r - b < v.val)
  let T := fun i : Fin d => univ.filter (fun x : Torus d n => x i ∈ S)
  have h : boundarySites d n ⊆ univ.biUnion T := by
    intro x hx
    have ho := (mem_boundarySites x).mp hx
    unfold interior at ho
    dsimp only at ho
    obtain ⟨i, hi⟩ := not_forall.mp ho
    refine mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    by_cases he : ((x i).val : ℝ) ≤ b
    · exact Or.inl he
    · exact Or.inr (lt_of_not_ge fun hh => hi ⟨lt_of_not_ge he, hh⟩)
  have hc : (boundarySites d n).card ≤ d * (S.card * (n : ℕ)^(d-1)) := by
    apply (card_le_card h).trans
    apply card_biUnion_le.trans
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
      (sum_le_sum (s := univ) (fun i _ => sites_in_strip S i))
  have hs : (S.card : ℝ) ≤ 4 * b :=
    strip_card n b (Real.one_le_rpow (side_one_le n) (by norm_num))
  rw [mul_assoc]
  exact (Nat.cast_le.mpr hc : ((boundarySites d n).card : ℝ) ≤ _).trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (by positivity)) (by positivity))

end ZeroAverageGFF
