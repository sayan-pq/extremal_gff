module
public import ZeroAverageGFF.BoxExit

/-! # Identifying the torus and lattice walks killed on the inner box -/

@[expose] public section
noncomputable section
open Set Finset

namespace ZeroAverageGFF
variable {d : ℕ} {n : ℕ+}

def projectSite (x : Lattice d) : Torus d n := fun i => x i

@[simp] theorem projectSite_liftSite (x : Torus d n) : projectSite (liftSite x) = x := by
  funext i
  exact (Int.cast_natCast (x i).val).trans (ZMod.natCast_zmod_val _)

theorem liftSite_injective : Function.Injective (liftSite (d := d) (n := n)) :=
  Function.LeftInverse.injective projectSite_liftSite

theorem liftSite_projectSite {x : Lattice d}
    (hx : ∀ i, 0 ≤ x i ∧ x i < (n : ℕ)) : liftSite (projectSite x : Torus d n) = x := by
  funext i
  change ((x i : ZMod n).val : ℤ) = x i
  exact (ZMod.val_intCast _).trans (Int.emod_eq_of_lt (hx i).1 (hx i).2)

def latticeInnerBox (d : ℕ) (n : ℕ+) : Set (Lattice d) :=
  {y | ∀ i, 1 ≤ y i ∧ y i ≤ ((n : ℕ) : ℤ) - 2}

def torusInnerBox (d : ℕ) (n : ℕ+) : Set (Torus d n) :=
  liftSite ⁻¹' latticeInnerBox d n

theorem projectSite_add (x : Lattice d) (i : Fin d) :
    projectSite (x + Pi.single i 1) = (projectSite x : Torus d n) + Pi.single i 1 := by
  funext j
  change ((x j + (Pi.single i (1 : ℤ) : Lattice d) j : ℤ) : ZMod n) = _
  by_cases h : j = i <;> simp [projectSite, h]

theorem projectSite_sub (x : Lattice d) (i : Fin d) :
    projectSite (x - Pi.single i 1) = (projectSite x : Torus d n) - Pi.single i 1 := by
  funext j
  change ((x j - (Pi.single i (1 : ℤ) : Lattice d) j : ℤ) : ZMod n) = _
  by_cases h : j = i <;> simp [projectSite, h]

theorem liftSite_add_inner {x : Torus d n} (hx : x ∈ torusInnerBox d n) (i : Fin d) :
    liftSite (x + Pi.single i 1) = liftSite x + Pi.single i 1 := by
  have h := liftSite_projectSite (n := n) (x := liftSite x + Pi.single i 1) (by
    intro j
    have hj : 1 ≤ liftSite x j ∧ liftSite x j ≤ ((n : ℕ) : ℤ) - 2 := hx j
    simp only [Pi.add_apply, Pi.single_apply]
    split <;> omega)
  simpa only [projectSite_add, projectSite_liftSite] using h

theorem liftSite_sub_inner {x : Torus d n} (hx : x ∈ torusInnerBox d n) (i : Fin d) :
    liftSite (x - Pi.single i 1) = liftSite x - Pi.single i 1 := by
  have h := liftSite_projectSite (n := n) (x := liftSite x - Pi.single i 1) (by
    intro j
    have hj : 1 ≤ liftSite x j ∧ liftSite x j ≤ ((n : ℕ) : ℤ) - 2 := hx j
    simp only [Pi.sub_apply, Pi.single_apply]
    split <;> omega)
  simpa only [projectSite_sub, projectSite_liftSite] using h

theorem killedStep_inner_lift (f : Lattice d → ℝ) :
    killedStep (torusInnerBox d n) (f ∘ liftSite) =
      killedStep (latticeInnerBox d n) f ∘ liftSite := by
  classical
  funext x
  by_cases hx : x ∈ torusInnerBox d n
  · have hx' : liftSite x ∈ latticeInnerBox d n := hx
    simp only [killedStep, Function.comp_apply, indicator_of_mem hx, indicator_of_mem hx',
      step, liftSite_add_inner hx, liftSite_sub_inner hx]
  · have hx' : liftSite x ∉ latticeInnerBox d n := hx
    simp only [killedStep, Function.comp_apply, indicator_of_notMem hx, indicator_of_notMem hx']

theorem killedIterate_inner_lift (f : Lattice d → ℝ) (k : ℕ) :
    (killedStep (torusInnerBox d n))^[k] (f ∘ liftSite) =
      (killedStep (latticeInnerBox d n))^[k] f ∘ liftSite := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, killedStep_inner_lift]

theorem occupation_inner_lift (f : Lattice d → ℝ) (x : Torus d n) :
    occupation (torusInnerBox d n) x (f ∘ liftSite) =
      occupation (latticeInnerBox d n) (liftSite x) f := by
  classical
  unfold occupation
  have he : (torusInnerBox d n).indicator (f ∘ liftSite) =
      ((latticeInnerBox d n).indicator f) ∘ liftSite := by
    funext y
    by_cases hy : liftSite y ∈ latticeInnerBox d n
    · exact (indicator_of_mem (show y ∈ torusInnerBox d n from hy) _).trans
        (indicator_of_mem hy _).symm
    · exact (indicator_of_notMem (show y ∉ torusInnerBox d n from hy) _).trans
        (indicator_of_notMem hy _).symm
  simp only [he, killedIterate_inner_lift, Function.comp_apply]

theorem killedGreen_inner_lift (x y : Torus d n) :
    killedGreen (torusInnerBox d n) x y =
      killedGreen (latticeInnerBox d n) (liftSite x) (liftSite y) := by
  unfold killedGreen
  rw [← occupation_inner_lift]
  congr 1
  funext z
  simp only [Function.comp_apply, liftSite_injective.eq_iff]

theorem torus_inner_exit_le (hd : 0 < d) (x : Torus d n) :
    occupation (torusInnerBox d n) x (fun _ => 1) ≤
      4 * (d : ℝ) * ((n : ℕ) : ℝ)^2 :=
  (occupation_inner_lift (fun _ => 1) x).trans_le (inner_box_exit_le hd n (liftSite x))


theorem atExit_inner_lift (f : Lattice d → ℝ) (x : Torus d n) :
    atExit (torusInnerBox d n) x (f ∘ liftSite) =
      atExit (latticeInnerBox d n) (liftSite x) f := by
  classical
  unfold atExit
  have he : (torusInnerBox d n)ᶜ.indicator (f ∘ liftSite) =
      ((latticeInnerBox d n)ᶜ.indicator f) ∘ liftSite := by
    funext y
    by_cases hy : liftSite y ∈ (latticeInnerBox d n)ᶜ
    · exact (indicator_of_mem (show y ∈ (torusInnerBox d n)ᶜ from hy) _).trans
        (indicator_of_mem hy _).symm
    · exact (indicator_of_notMem (show y ∉ (torusInnerBox d n)ᶜ from hy) _).trans
        (indicator_of_notMem hy _).symm
  simp only [he, killedIterate_inner_lift, Function.comp_apply]

end ZeroAverageGFF
