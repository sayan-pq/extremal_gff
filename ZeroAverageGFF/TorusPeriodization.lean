module
public import ZeroAverageGFF.BoxProjection
public import ZeroAverageGFF.Transience

/-! # Periodizing the lattice transition probabilities -/

@[expose] public section
noncomputable section
open Finset

namespace ZeroAverageGFF
variable {d : ℕ} {n : ℕ+}

/-- A walk cannot reach a site if one coordinate is farther away than
the total number of steps. -/
theorem lattice_transition_eq_zero_of_coord (k : ℕ) (x y : Lattice d) (i : Fin d)
    (h : (k : ℤ) < |x i-y i|) : transition k x y = 0 := by
  induction k generalizing x with
  | zero =>
    have hn : x ≠ y := by rintro rfl; simp at h
    simp [transition_zero, hn]
  | succ k ih =>
    rw [transition_succ]
    unfold step
    have hterm (j : Fin d) :
        transition k (x + Pi.single j 1) y + transition k (x - Pi.single j 1) y = 0 := by
      have hb : |(Pi.single j (1 : ℤ) : Lattice d) i| ≤ 1 := by
        by_cases hji : i = j <;> simp [hji]
      have hp : (k : ℤ) < |(x + Pi.single j 1 : Lattice d) i - y i| := by
        rw [Pi.add_apply, add_sub_right_comm]
        have hh := abs_sub (x i-y i + (Pi.single j (1 : ℤ) : Lattice d) i)
          ((Pi.single j (1 : ℤ) : Lattice d) i)
        rw [add_sub_cancel_right] at hh
        push_cast at h
        omega
      have hm : (k : ℤ) < |(x - Pi.single j 1 : Lattice d) i - y i| := by
        rw [Pi.sub_apply, sub_right_comm]
        have hh := abs_add_le (x i-y i - (Pi.single j (1 : ℤ) : Lattice d) i)
          ((Pi.single j (1 : ℤ) : Lattice d) i)
        rw [sub_add_cancel] at hh
        push_cast at h
        omega
      rw [ih _ hp, ih _ hm, add_zero]
    simp_rw [hterm, sum_const_zero, zero_div]

theorem lattice_transition_finite_support (k : ℕ) (x : Lattice d) :
    Set.Finite (Function.support (fun y : Lattice d => transition k x y)) := by
  classical
  let B := Fintype.piFinset (fun i : Fin d => Icc (x i-k : ℤ) (x i+k : ℤ))
  apply B.finite_toSet.subset
  intro y hy
  apply Fintype.mem_piFinset.mpr
  intro i
  apply mem_Icc.mpr
  have h : |x i-y i| ≤ (k : ℤ) := le_of_not_gt fun hh =>
    hy (lattice_transition_eq_zero_of_coord k x y i hh)
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  omega

/-- The periodized transition kernel, written as a sum over the projection
fiber. Each series has finite support at fixed time. -/
def periodizedTransition (k : ℕ) (x : Lattice d) (y : Torus d n) : ℝ :=
  ∑' z : Lattice d, if projectSite z = y then transition k x z else 0

private theorem periodizedTransition_summable (k : ℕ) (x : Lattice d) (y : Torus d n) :
    Summable (fun z : Lattice d => if projectSite z = y then transition k x z else 0) := by
  refine summable_of_ne_finset_zero (s := (lattice_transition_finite_support k x).toFinset) ?_
  intro z hz
  have hzero : transition k x z = 0 := by
    simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hz
  simp [hzero]

/-- The discrete projection identity used before summing over short times
in the torus Green estimate. -/
theorem transition_projectSite_eq_periodized (k : ℕ) (x : Lattice d) (y : Torus d n) :
    transition k (projectSite x) y = periodizedTransition k x y := by
  classical
  induction k generalizing x with
  | zero =>
    unfold periodizedTransition
    rw [transition_zero, tsum_eq_single x]
    · by_cases h : projectSite x = y <;> simp [transition_zero, h]
    · intro z hz
      simp [transition_zero, Ne.symm hz]
  | succ k ih =>
    rw [transition_succ]
    unfold step
    simp_rw [← projectSite_add, ← projectSite_sub, ih]
    unfold periodizedTransition
    have hsum (i : Fin d) := (periodizedTransition_summable k (x+Pi.single i 1) y).tsum_add
      (periodizedTransition_summable k (x-Pi.single i 1) y)
    simp_rw [← hsum]
    rw [← Summable.tsum_finsetSum, ← tsum_div_const]
    · apply tsum_congr
      intro z
      by_cases hz : projectSite z = y
      · simp only [hz, ite_true, transition_succ, step]
      · simp [hz]
    · intro i _
      exact (periodizedTransition_summable k (x+Pi.single i 1) y).add
        (periodizedTransition_summable k (x-Pi.single i 1) y)


/-- The lattice points over a torus site are its lift plus all multiples
of the side length in each coordinate. -/
def projectSiteFiberEquiv (y : Torus d n) : Lattice d ≃ {z : Lattice d // projectSite z = y} :=
  Equiv.ofBijective (fun v => ⟨fun i => liftSite y i + (n : ℕ)*(v i), by
    funext i
    change ((liftSite y i + (n : ℕ)*(v i) : ℤ) : ZMod n) = y i
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
    exact congrFun (projectSite_liftSite y) i⟩) (by
    constructor
    · intro v w h
      funext i
      have he := congrFun (congrArg Subtype.val h) i
      have hn : ((n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
      exact mul_left_cancel₀ hn (add_left_cancel he)
    · intro z
      have hv (i : Fin d) : ((n : ℕ) : ℤ) ∣ z.val i - liftSite y i := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        rw [Int.cast_sub, show (z.val i : ZMod n) = y i from congrFun z.property i,
          show (liftSite y i : ZMod n) = y i from congrFun (projectSite_liftSite y) i, sub_self]
      choose v hv using hv
      refine ⟨v, Subtype.ext (funext fun i => ?_)⟩
      have hh := hv i
      change liftSite y i + (n : ℕ)*(v i) = z.val i
      omega)

theorem torus_transition_eq_sum_lifts (k : ℕ) (x : Lattice d) (y : Torus d n) :
    transition k (projectSite x) y =
      ∑' v : Lattice d, transition k x (fun i => liftSite y i + (n : ℕ)*(v i)) := by
  rw [transition_projectSite_eq_periodized, periodizedTransition]
  calc
    _ = ∑' z : {z : Lattice d // projectSite z = y}, transition k x z.val := by
      calc
        _ = ∑' z : Lattice d, {w | projectSite w = y}.indicator (transition k x) z := by
          apply tsum_congr
          intro z
          by_cases hz : projectSite z = y <;> simp [hz]
        _ = _ := (_root_.tsum_subtype {z : Lattice d | projectSite z = y} (transition k x)).symm
    _ = _ := ((projectSiteFiberEquiv y).tsum_eq (fun z => transition k x z.val)).symm


/-- Periodization commutes with the finite occupation sum used in the
short-time part of the torus Green bound. -/
theorem torus_transition_partial_sum_eq_sum_lifts (K : ℕ) (x y : Torus d n) :
    (∑ k ∈ range K, transition k x y) =
      ∑' v : Lattice d, ∑ k ∈ range K,
        transition k (liftSite x) (fun i => liftSite y i + (n : ℕ)*(v i)) := by
  rw [Summable.tsum_finsetSum]
  · apply sum_congr rfl
    intro k _
    simpa only [projectSite_liftSite] using torus_transition_eq_sum_lifts k (liftSite x) y
  · intro k _
    let f (v : Lattice d) : Lattice d := (projectSiteFiberEquiv y v).val
    have hf : Function.Injective f := Subtype.val_injective.comp (projectSiteFiberEquiv y).injective
    let B := Function.support (fun z => transition k (liftSite x) z)
    have hfin : (f ⁻¹' B).Finite :=
      Set.Finite.preimage hf.injOn (lattice_transition_finite_support k (liftSite x))
    refine summable_of_ne_finset_zero (s := hfin.toFinset) ?_
    intro v hv
    change transition k (liftSite x) (f v) = 0
    simpa only [Set.Finite.mem_toFinset, Set.mem_preimage, B, Function.mem_support, not_not] using hv

end ZeroAverageGFF
