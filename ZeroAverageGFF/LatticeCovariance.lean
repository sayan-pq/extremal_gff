module
public import ZeroAverageGFF.TransitionQuadratic

public import ZeroAverageGFF.GaussianExtension
public import ZeroAverageGFF.Transience
/-! # Positive semidefiniteness of the transient lattice Green kernel -/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Topology

namespace ZeroAverageGFF
variable {d : ℕ} {n : ℕ+}

theorem transition_projectSite_of_no_wrap (k : ℕ) (x y : Lattice d)
    (h : ∀ i, |x i - y i| + (k : ℤ) < (n : ℕ)) :
    transition k (projectSite x : Torus d n) (projectSite y) = transition k x y := by
  induction k generalizing x with
  | zero =>
    simp only [transition_zero]
    have he : (projectSite x : Torus d n) = projectSite y ↔ x = y := by
      refine ⟨fun hh => ?_, congrArg projectSite⟩
      funext i
      have eq := congrFun hh i
      change (x i : ZMod n) = (y i : ZMod n) at eq
      have hz : ((x i - y i : ℤ) : ZMod n) = 0 := by rw [Int.cast_sub, eq, sub_self]
      have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
      have hlt : (x i - y i).natAbs < (n : ℕ) := by
        have hh : ((x i - y i).natAbs : ℤ) < ((n : ℕ) : ℤ) := by simpa [Int.natCast_natAbs] using h i
        exact_mod_cast hh
      exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hv (by simpa using hlt))
    rw [if_congr he rfl rfl]
  | succ k ih =>
    rw [transition_succ, transition_succ]
    unfold step
    congr 1
    apply sum_congr rfl
    intro i _
    rw [← projectSite_add, ← projectSite_sub]
    apply congrArg₂ (· + ·)
    · apply ih
      intro j
      have hh := h j
      have hp : |(Pi.single i (1 : ℤ) : Lattice d) j| ≤ 1 := by
        by_cases e : j = i <;> simp [e]
      rw [Pi.add_apply, add_sub_right_comm]
      linarith only [abs_add_le (x j - y j) ((Pi.single i (1 : ℤ) : Lattice d) j), hp,
        show |x j - y j| + (k : ℤ) + 1 < (n : ℕ) by simpa [Nat.cast_succ, add_assoc] using hh]
    · apply ih
      intro j
      have hh := h j
      have hp : |(Pi.single i (1 : ℤ) : Lattice d) j| ≤ 1 := by
        by_cases e : j = i <;> simp [e]
      rw [Pi.sub_apply, sub_right_comm]
      linarith only [abs_sub (x j - y j) ((Pi.single i (1 : ℤ) : Lattice d) j), hp,
        show |x j - y j| + (k : ℤ) + 1 < (n : ℕ) by simpa [Nat.cast_succ, add_assoc] using hh]

theorem lattice_paired_transition_posSemidef (hd : 0 < d) (k : ℕ) (I : Finset (Lattice d)) :
    Matrix.PosSemidef ((fun x y : I =>
      transition (k+k) x.val y.val + transition (k+k+1) x.val y.val) : Matrix I I ℝ) := by
  let B := ∑ p : I × I × Fin d, (p.1.val p.2.2 - p.2.1.val p.2.2).natAbs
  let n : ℕ+ := ⟨B + 2*k + 2, by omega⟩
  have hw (x y : I) (j : Fin d) : |x.val j - y.val j| + ((k+k+1 : ℕ) : ℤ) < (n : ℕ) := by
    have h : (x.val j - y.val j).natAbs ≤ B :=
      single_le_sum (f := fun p : I × I × Fin d =>
        (p.1.val p.2.2 - p.2.1.val p.2.2).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ (x,y,j))
    have h' : |x.val j - y.val j| ≤ (B : ℤ) := by simpa [Int.natCast_natAbs] using (show ((x.val j - y.val j).natAbs : ℤ) ≤ (B : ℤ) by exact_mod_cast h)
    change _ < ((B + 2*k + 2 : ℕ) : ℤ)
    omega
  have hp := (torus_paired_transition_posSemidef (n := n) hd k).submatrix
    (fun x : I => projectSite x.val)
  suffices he : ((fun x y : I => transition (k+k) x.val y.val + transition (k+k+1) x.val y.val) : Matrix I I ℝ) = (Matrix.submatrix (fun x y : Torus d n => transition (k+k) x y + transition (k+k+1) x y) (fun x : I => projectSite x.val) (fun x : I => projectSite x.val)) by rw [he]; exact hp
  ext x y
  change _ = transition (k+k) (projectSite x.val : Torus d n) (projectSite y.val) +
    transition (k+k+1) (projectSite x.val : Torus d n) (projectSite y.val)
  rw [transition_projectSite_of_no_wrap _ _ _ (hw x y),
    transition_projectSite_of_no_wrap _ _ _ (fun j => by have h := hw x y j; omega)]


theorem latticeGreen_positive : LatticeGreenPositive := by
  intro d hd I
  classical
  let partialKernel : ℕ → Matrix I I ℝ := fun m x y =>
    ∑ k ∈ range (m+m), transition k x.val y.val
  have hp (m : ℕ) : (partialKernel m).PosSemidef := by
    induction m with
    | zero => exact Matrix.PosSemidef.zero
    | succ m ih =>
      have he : partialKernel (m+1) = partialKernel m + Matrix.of (fun x y : I =>
          transition (m+m) x.val y.val + transition (m+m+1) x.val y.val) := by
        ext x y
        change (∑ k ∈ range ((m+1)+(m+1)), transition k x.val y.val) = _
        rw [show (m+1)+(m+1) = m+m+1+1 by omega, sum_range_succ, sum_range_succ]
        exact add_assoc _ _ _
      rw [he]
      exact ih.add (lattice_paired_transition_posSemidef (by omega) m I)
  have ht (x y : I) : Tendsto (fun m => partialKernel m x y) atTop (𝓝 (latticeGreen x.val y.val)) := by
    exact (summable_transition hd x.val y.val).hasSum.tendsto_sum_nat.comp
      (tendsto_atTop_mono (fun m : ℕ => show m ≤ m+m by omega) tendsto_id)
  refine ⟨?_, fun v => ?_⟩
  · ext x y
    change star (latticeGreen y.val x.val) = latticeGreen x.val y.val
    rw [star_trivial]
    exact tsum_congr fun k => transition_symm k y.val x.val
  · refine ge_of_tendsto (f := fun m =>
      v.sum fun i vi => v.sum fun j vj => star vi * partialKernel m i j * vj) (show Tendsto _ atTop _ from ?_) ?_
    · simp only [Finsupp.sum]
      exact tendsto_finsetSum _ fun i _ =>
        tendsto_finsetSum _ fun j _ => ((ht i j).const_mul _).mul_const _
    · exact Eventually.of_forall fun m => (hp m).2 v

theorem lattice_gff_exists : LatticeExistence :=
  latticeExistence_of_positive latticeGreen_positive

end ZeroAverageGFF
