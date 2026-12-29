module
public import ZeroAverageGFF.ExitBoundary
public import ZeroAverageGFF.GaussianTail

/-! # The first-exit comparison for the diagonal variance -/

@[expose] public section
noncomputable section
open Set

namespace ZeroAverageGFF
variable {d : ℕ} {n : ℕ+}

/-- Equation (17) before inserting the off-diagonal Green function bounds. -/
theorem diagonal_comparison (hd : 3 ≤ d) (htorus : Lemma26)
    (x : Torus d n) (hx : x ∈ torusInnerBox d n) {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    (hL : ∀ z ∈ exteriorBoundary (latticeInnerBox d n), |latticeGreen z (liftSite x)| ≤ B)
    (hT : ∀ z ∈ exteriorBoundary (torusInnerBox d n), |torusGreen z x| ≤ C) :
    varianceError d n ≤ B + C + 4 * (d : ℝ) * ((n : ℕ) : ℝ)^2 / ((n : ℕ) : ℝ)^d := by
  have proper {S : Type} {U : Set S} {z : S} (hz : z ∉ U) : U ⊂ univ :=
    ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun h => hz (h ▸ mem_univ z)⟩
  have hn : (0 : ℤ) ≤ ((n : ℕ) : ℤ) := by positivity
  have hzeroL : (0 : Lattice d) ∉ latticeInnerBox d n := by
    intro h
    have hh := h ⟨0, by omega⟩
    simpa using hh.1
  have hzeroT : (0 : Torus d n) ∉ torusInnerBox d n := by
    intro h
    apply hzeroL
    have he : liftSite (0 : Torus d n) = 0 := by
      funext i
      simp [liftSite]
    exact he ▸ h
  have h₁ := lemma_2_5 d hd _ (proper hzeroL) (liftSite x) (liftSite x)
  have h₂ := htorus d hd n _ (proper hzeroT) x x
  rw [latticeGreen_self] at h₁
  rw [torusGreen_self, killedGreen_inner_lift] at h₂
  have hl := abs_atExit_le (by omega : 0 < d) _ (liftSite x) hx _ hB hL
  have ht := abs_atExit_le (by omega : 0 < d) _ x hx _ hC hT
  have he := torus_inner_exit_le (by omega : 0 < d) x
  have hnon : 0 ≤ occupation (torusInnerBox d n) x (fun _ => 1) :=
    tsum_nonneg fun k => killed_iterate_nonneg _ _
      (indicator_nonneg fun _ _ => zero_le_one) k x
  have hr : 0 < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hu := div_le_div_of_nonneg_right he (pow_pos hr d).le
  have hv := div_nonneg hnon (pow_pos hr d).le
  unfold varianceError
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp hl).1, (abs_le.mp hl).2, (abs_le.mp ht).1, (abs_le.mp ht).2]

def innerCenter (d : ℕ) (n : ℕ+) : Torus d n := fun _ => (((n : ℕ) / 2 : ℕ) : ZMod n)

theorem liftSite_innerCenter (d : ℕ) (n : ℕ+) (i : Fin d) :
    liftSite (innerCenter d n) i = (((n : ℕ) / 2 : ℕ) : ℤ) := by
  unfold liftSite innerCenter
  rw [ZMod.val_natCast_of_lt (Nat.div_lt_self n.pos (by decide))]

theorem innerCenter_mem (hn : 4 ≤ (n : ℕ)) : innerCenter d n ∈ torusInnerBox d n := by
  intro i
  rw [liftSite_innerCenter]
  omega

theorem lattice_boundary_dist (hn : 8 ≤ (n : ℕ)) {z : Lattice d}
    (hz : z ∈ exteriorBoundary (latticeInnerBox d n)) :
    ((n : ℕ) : ℝ) / 4 ≤ latticeDistance z (liftSite (innerCenter d n)) := by
  obtain ⟨_, j, hj⟩ := lattice_inner_boundary_coordinate hz
  have hn' : (8 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast hn
  have hm : (((n : ℕ) / 2 : ℕ) : ℝ) * 2 ≤ ((n : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (n : ℕ) 2
  have hm' : ((n : ℕ) : ℝ) < (((n : ℕ) / 2 : ℕ) : ℝ) * 2 + 2 := by
    exact_mod_cast (show (n : ℕ) < ((n : ℕ) / 2) * 2 + 2 by omega)
  have hcoord : ((n : ℕ) : ℝ) / 4 ≤
      |(z j : ℝ) - (liftSite (innerCenter d n) j : ℝ)| := by
    rw [liftSite_innerCenter, Int.cast_natCast]
    rcases hj with h | h
    · rw [h, Int.cast_zero]
      linarith [neg_le_abs (0 - (((n : ℕ) / 2 : ℕ) : ℝ))]
    · rw [h, Int.cast_sub, Int.cast_natCast, Int.cast_one]
      linarith [le_abs_self (((n : ℕ) : ℝ) - 1 - (((n : ℕ) / 2 : ℕ) : ℝ))]
  apply hcoord.trans
  unfold latticeDistance
  rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => ((z i : ℝ) - (liftSite (innerCenter d n) i : ℝ))^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))


theorem liftSite_torus_boundary {z : Torus d n}
    (hz : z ∈ exteriorBoundary (torusInnerBox d n)) :
    liftSite z ∈ exteriorBoundary (latticeInnerBox d n) := by
  obtain ⟨hout, x, hx, i, hs⟩ := hz
  refine ⟨hout, liftSite x, hx, i, ?_⟩
  rcases hs with rfl | rfl
  · exact Or.inl (liftSite_add_inner hx i)
  · exact Or.inr (liftSite_sub_inner hx i)

private theorem cyclic_coordinate_bound {a b : ZMod n} {r : ℤ}
    (h₁ : r ≤ (a.val : ℤ) - b.val) (h₂ : (a.val : ℤ) - b.val ≤ (n : ℕ) - r)
    (hr : 0 ≤ r) : r ≤ (min (a - b).val (b - a).val : ℕ) := by
  have hn : (0 : ℤ) < (n : ℕ) := by exact_mod_cast n.pos
  have hsub : ↑(a - b).val = ((a.val : ℤ) - b.val) % (n : ℕ) := by
    rw [← ZMod.val_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hadd : ↑(b - a).val = ((b.val : ℤ) - a.val) % (n : ℕ) := by
    rw [← ZMod.val_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  push_cast
  apply le_min
  · rw [hsub]
    by_cases h : r = 0
    · simpa [h] using Int.emod_nonneg ((a.val : ℤ) - b.val) hn.ne'
    · rw [Int.emod_eq_of_lt (by linarith) (by linarith [lt_of_le_of_ne hr (Ne.symm h)])]
      exact h₁
  · rw [hadd]
    by_cases h : r = 0
    · simpa [h] using Int.emod_nonneg ((b.val : ℤ) - a.val) hn.ne'
    · have eq : ((b.val : ℤ) - a.val) % (n : ℕ) =
          ((b.val : ℤ) - a.val + (n : ℕ)) % (n : ℕ) := by simp
      rw [eq, Int.emod_eq_of_lt (by linarith) (by linarith [lt_of_le_of_ne hr (Ne.symm h)])]
      linarith

theorem torus_boundary_dist (hn : 8 ≤ (n : ℕ)) {z : Torus d n}
    (hz : z ∈ exteriorBoundary (torusInnerBox d n)) :
    (((n : ℕ) / 4 : ℕ) : ℝ) ≤ torusDistance z (innerCenter d n) := by
  obtain ⟨_, j, hj⟩ := lattice_inner_boundary_coordinate (liftSite_torus_boundary hz)
  have hc := liftSite_innerCenter d n j
  change (((innerCenter d n) j).val : ℤ) = (((n : ℕ) / 2 : ℕ) : ℤ) at hc
  change ((z j).val : ℤ) = 0 ∨ ((z j).val : ℤ) = ((n : ℕ) : ℤ) - 1 at hj
  have hbound : (((n : ℕ) / 4 : ℕ) : ℤ) ≤
      (min (z j - innerCenter d n j).val (innerCenter d n j - z j).val : ℕ) := by
    rcases hj with h | h
    · rw [min_comm]
      apply cyclic_coordinate_bound <;> omega
    · apply cyclic_coordinate_bound <;> omega
  unfold torusDistance
  exact_mod_cast (Int.ofNat_le.mp hbound).trans (Finset.single_le_sum
    (f := fun j => min (z j - innerCenter d n j).val (innerCenter d n j - z j).val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

end ZeroAverageGFF
