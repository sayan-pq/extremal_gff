module
public import ZeroAverageGFF.FiniteExit

/-! # Quadratic exit-time estimate used in the diagonal comparison -/

@[expose] public section
noncomputable section
open Set Finset

namespace ZeroAverageGFF
variable {d : ℕ}

private def boxPotential (r : ℝ) (x : Lattice d) : ℝ :=
  max 0 (100000 + (d : ℝ) * (r + 1)^2 - Barrier.radius x)

private theorem radius_le_of_box {r : ℝ} {x : Lattice d}
    (hx : ∀ i, |(x i : ℝ)| ≤ r) :
    Barrier.radius x ≤ 100000 + (d : ℝ) * r^2 := by
  unfold Barrier.radius
  apply add_le_add_right
  calc
    _ ≤ ∑ _i : Fin d, r^2 := sum_le_sum fun i _ => by
      rw [← sq_abs (x i : ℝ)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    _ = _ := by simp

private theorem lattice_box_drift (hd : 0 < d) (V : Set (Lattice d)) {r : ℝ}
    (hV : ∀ x ∈ V, ∀ i, |(x i : ℝ)| ≤ r) (x : Lattice d) :
    V.indicator (fun _ => (1 : ℝ)) x + killedStep V (boxPotential r) x ≤ boxPotential r x := by
  by_cases hx : x ∈ V
  · have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    let M := 100000 + (d : ℝ) * (r+1)^2
    have hb (y : Lattice d) (hy : ∀ i, |(y i : ℝ)| ≤ r+1) :
        boxPotential r y = M - Barrier.radius y :=
      max_eq_right (sub_nonneg.mpr (radius_le_of_box hy))
    have hplus (i : Fin d) : boxPotential r (x + Pi.single i 1) =
        M - Barrier.radius x - (1 + 2 * (x i : ℝ)) := by
      rw [hb, Barrier.radius_add]
      · ring
      · intro j
        rw [Pi.add_apply, Int.cast_add]
        apply (abs_add_le _ _).trans (add_le_add (hV x hx j) _)
        by_cases h : j = i <;> simp [h]
    have hminus (i : Fin d) : boxPotential r (x - Pi.single i 1) =
        M - Barrier.radius x - (1 - 2 * (x i : ℝ)) := by
      rw [hb, Barrier.radius_sub]
      · ring
      · intro j
        rw [Pi.sub_apply, Int.cast_sub]
        apply (abs_sub _ _).trans (add_le_add (hV x hx j) _)
        by_cases h : j = i <;> simp [h]
    have hs : step (boxPotential r) x = M - Barrier.radius x - 1 := by
      unfold step
      simp_rw [hplus, hminus]
      rw [show (∑ i : Fin d, (M - Barrier.radius x - (1+2*(x i : ℝ)) +
            (M - Barrier.radius x - (1-2*(x i : ℝ))))) =
          ∑ _i : Fin d, 2 * (M - Barrier.radius x - 1) from
        sum_congr rfl (fun _ _ => by ring)]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    simp only [indicator_of_mem hx, killedStep, hs]
    rw [hb x (fun i => (hV x hx i).trans (by linarith))]
    linarith
  · simp [killedStep, hx, boxPotential]

/-- The expected number of steps before leaving a lattice region contained
in a box of radius r is at most d(r+1)², uniformly over the starting point. -/
theorem lattice_box_exit_le (hd : 0 < d) (V : Set (Lattice d)) {r : ℝ}
    (hV : ∀ x ∈ V, ∀ i, |(x i : ℝ)| ≤ r) (x : Lattice d) :
    occupation V x (fun _ => 1) ≤ (d : ℝ) * (r+1)^2 := by
  have h := occupation_partial_sum_le_of_drift V (boxPotential r)
    (fun _ => le_max_left _ _) zero_lt_one (lattice_box_drift hd V hV) x
  have hs := Real.tsum_le_of_sum_range_le (fun k => killed_iterate_nonneg V _
    (Set.indicator_nonneg (fun _ _ => zero_le_one)) k x) h
  apply hs.trans
  rw [div_one]
  unfold boxPotential Barrier.radius
  have hnon : 0 ≤ ∑ i : Fin d, (x i : ℝ)^2 := sum_nonneg fun _ _ => sq_nonneg _
  exact max_le (by positivity) (by linarith)

/-- The inner lattice box in the diagonal comparison has mean exit time
bounded by a dimension-dependent constant times the squared side length. -/
theorem inner_box_exit_le (hd : 0 < d) (n : ℕ+) (x : Lattice d) :
    occupation {y : Lattice d | ∀ i, 1 ≤ y i ∧ y i ≤ (n : ℕ) - 2} x (fun _ => 1)
      ≤ 4 * (d : ℝ) * ((n : ℕ) : ℝ)^2 := by
  have hn : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  apply (lattice_box_exit_le hd _ (r := ((n : ℕ) : ℝ)) ?_ x).trans
  · have hm := pow_le_pow_left₀ (show 0 ≤ ((n : ℕ) : ℝ) + 1 by positivity)
      (show ((n : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℕ) : ℝ) by linarith) 2
    nlinarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ (d : ℝ) by positivity)]
  · intro y hy i
    have hy' : 1 ≤ y i ∧ y i ≤ (((n : ℕ) : ℤ) - 2) := hy i
    rw [abs_of_nonneg (by exact_mod_cast (zero_le_one.trans hy'.1))]
    exact_mod_cast hy'.2.trans (sub_le_self _ (by decide : (0 : ℤ) ≤ 2))

end ZeroAverageGFF
