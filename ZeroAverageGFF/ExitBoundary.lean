module
public import ZeroAverageGFF.BoxProjection

/-! # Bounds on the boundary terms in the first-exit decomposition -/

@[expose] public section
noncomputable section
open Set Finset

namespace ZeroAverageGFF
variable {d : ℕ} {R : Type} [AddGroup R] [One R]

def exteriorBoundary (V : Set (Fin d → R)) : Set (Fin d → R) :=
  {y | y ∉ V ∧ ∃ x ∈ V, ∃ i : Fin d, y = x + Pi.single i 1 ∨ y = x - Pi.single i 1}

theorem killedIterate_mono (V : Set (Fin d → R)) (k : ℕ)
    {f g : (Fin d → R) → ℝ} (h : f ≤ g) : (killedStep V)^[k] f ≤ (killedStep V)^[k] g := by
  induction k with
  | zero => exact h
  | succ k ih => simp only [Function.iterate_succ_apply']; exact killedStep_mono V ih

theorem killedIterate_congr_inside (V : Set (Fin d → R)) {f g : (Fin d → R) → ℝ}
    (h : ∀ x ∈ V, ∀ i : Fin d,
      f (x + Pi.single i 1) = g (x + Pi.single i 1) ∧
      f (x - Pi.single i 1) = g (x - Pi.single i 1)) (k : ℕ) :
    (killedStep V)^[k+1] f = (killedStep V)^[k+1] g := by
  have he : killedStep V f = killedStep V g := by
    funext x
    by_cases hx : x ∈ V
    · simp only [killedStep, indicator_of_mem hx, step]
      congr 1
      exact sum_congr rfl fun i _ => congrArg₂ (· + ·) (h x hx i).1 (h x hx i).2
    · simp [killedStep, hx]
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, he]

theorem exitMass_partial_le (hd : 0 < d) (V : Set (Fin d → R)) (x : Fin d → R) :
    ∀ k : ℕ, ∑ i ∈ range k, (killedStep V)^[i] (Vᶜ.indicator (fun _ => 1)) x ≤ 1 := by
  let H := fun k : ℕ => (killedStep V)^[k] (fun _ => (1 : ℝ)) x
  have he : (fun _ : Fin d → R => (1 : ℝ)) =
      Vᶜ.indicator (fun _ => 1) + killedStep V (fun _ => 1) := by
    funext y
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    by_cases hy : y ∈ V
    · simp [hy, killedStep, step, ← two_mul, mul_comm (d : ℝ) 2, hd'.ne']
    · simp [hy, killedStep]
  have hdiff (k : ℕ) : (killedStep V)^[k] (Vᶜ.indicator (fun _ => 1)) x = H k - H (k+1) := by
    rw [eq_sub_iff_add_eq]
    change _ + (killedStep V)^[k+1] (fun _ => 1) x = (killedStep V)^[k] (fun _ => 1) x
    conv_rhs => rw [he, killed_iterate_add]
    rw [Function.iterate_succ_apply]
    rfl
  intro k
  simp_rw [hdiff, sum_range_sub']
  exact sub_le_self _ (killed_iterate_nonneg V _ (fun _ => zero_le_one) k x)

theorem atExit_boundary_eq (V : Set (Fin d → R)) (x : Fin d → R) (hx : x ∈ V)
    (f : (Fin d → R) → ℝ) :
    atExit V x f = ∑' k : ℕ, (killedStep V)^[k] ((exteriorBoundary V).indicator f) x := by
  classical
  unfold atExit
  apply tsum_congr
  intro k
  cases k with
  | zero =>
    exact (indicator_of_notMem (show x ∉ Vᶜ from not_not_intro hx) _).trans
      (indicator_of_notMem (show x ∉ exteriorBoundary V from fun h => h.1 hx) _).symm
  | succ k =>
    apply congrFun (killedIterate_congr_inside V ?_ k) x
    intro y hy i
    constructor
    · by_cases h : y + Pi.single i 1 ∈ V
      · simp [h, exteriorBoundary]
      · rw [indicator_of_mem (show y + Pi.single i 1 ∈ Vᶜ from h),
          indicator_of_mem (show y + Pi.single i 1 ∈ exteriorBoundary V from
            ⟨h, y, hy, i, Or.inl rfl⟩)]
    · by_cases h : y - Pi.single i 1 ∈ V
      · simp [h, exteriorBoundary]
      · rw [indicator_of_mem (show y - Pi.single i 1 ∈ Vᶜ from h),
          indicator_of_mem (show y - Pi.single i 1 ∈ exteriorBoundary V from
            ⟨h, y, hy, i, Or.inr rfl⟩)]


theorem killedIterate_mul (V : Set (Fin d → R)) (k : ℕ) (c : ℝ)
    (f : (Fin d → R) → ℝ) :
    (killedStep V)^[k] (fun z => c * f z) = fun z => c * (killedStep V)^[k] f z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have he : (fun z => c * (killedStep V)^[k] f z) =
        fun z => (killedStep V)^[k] f z / c⁻¹ := by
      funext z; simp [div_eq_mul_inv, mul_comm]
    rw [he, killedStep_div]
    simp [Function.iterate_succ_apply', div_eq_mul_inv, mul_comm]

/-- A uniform estimate of the function on the exterior boundary bounds its
first-exit expectation when the walk starts inside. -/
theorem abs_atExit_le (hd : 0 < d) (V : Set (Fin d → R)) (x : Fin d → R)
    (hx : x ∈ V) (f : (Fin d → R) → ℝ) {B : ℝ} (hB : 0 < B)
    (hf : ∀ y ∈ exteriorBoundary V, |f y| ≤ B) : |atExit V x f| ≤ B := by
  let e := Vᶜ.indicator (fun _ : Fin d → R => (1 : ℝ))
  have he (k) : 0 ≤ (killedStep V)^[k] e x :=
    killed_iterate_nonneg V _ (indicator_nonneg fun _ _ => zero_le_one) k x
  have hs := summable_of_sum_range_le he (exitMass_partial_le hd V x)
  have ht : (∑' k, (killedStep V)^[k] e x) ≤ 1 :=
    Real.tsum_le_of_sum_range_le he (exitMass_partial_le hd V x)
  let g := (exteriorBoundary V).indicator f
  have bounds (y) : -B * e y ≤ g y ∧ g y ≤ B * e y := by
    by_cases hy : y ∈ exteriorBoundary V
    · have hy' : y ∈ Vᶜ := hy.1
      simpa [e, g, hy, indicator_of_mem hy'] using abs_le.mp (hf y hy)
    · have hn : g y = 0 := indicator_of_notMem hy _
      rw [hn, neg_mul, neg_nonpos]
      have he' : 0 ≤ e y := indicator_nonneg (fun _ _ => zero_le_one) y
      exact ⟨mul_nonneg hB.le he', mul_nonneg hB.le he'⟩
  have hb (k) : |(killedStep V)^[k] g x| ≤ B * (killedStep V)^[k] e x := by
    rw [abs_le, ← neg_mul]
    have hlo := killedIterate_mono V k (fun y => (bounds y).1) x
    have hhi := killedIterate_mono V k (fun y => (bounds y).2) x
    rw [killedIterate_mul V k (-B) e] at hlo
    rw [killedIterate_mul V k B e] at hhi
    exact ⟨hlo, hhi⟩
  have hnorm : ∀ k, ‖(killedStep V)^[k] g x‖ ≤ B * (killedStep V)^[k] e x :=
    fun k => by simpa only [Real.norm_eq_abs] using hb k
  rw [atExit_boundary_eq V x hx f, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑' k, ‖(killedStep V)^[k] g x‖ :=
      norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm (hs.mul_left B))
    _ ≤ ∑' k, B * (killedStep V)^[k] e x :=
      Summable.tsum_le_tsum hnorm
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm (hs.mul_left B)) (hs.mul_left B)
    _ ≤ B := by
      rw [tsum_mul_left]
      conv_rhs => rw [← mul_one B]
      exact mul_le_mul_of_nonneg_left ht hB.le


theorem lattice_inner_boundary_coordinate {d : ℕ} {n : ℕ+} {y : Lattice d}
    (hy : y ∈ exteriorBoundary (latticeInnerBox d n)) :
    (∀ j, 0 ≤ y j ∧ y j ≤ ((n : ℕ) : ℤ) - 1) ∧
      ∃ j, y j = 0 ∨ y j = ((n : ℕ) : ℤ) - 1 := by
  obtain ⟨hout, x, hx, i, hstep⟩ := hy
  have hall : ∀ j, 0 ≤ y j ∧ y j ≤ ((n : ℕ) : ℤ) - 1 := by
    intro j
    have hh : 1 ≤ x j ∧ x j ≤ ((n : ℕ) : ℤ) - 2 := hx j
    rcases hstep with rfl | rfl
    · simp only [Pi.add_apply, Pi.single_apply]
      split <;> omega
    · simp only [Pi.sub_apply, Pi.single_apply]
      split <;> omega
  refine ⟨hall, ?_⟩
  obtain ⟨j, hj⟩ := not_forall.mp hout
  have hl := hall j
  exact ⟨j, by omega⟩

end ZeroAverageGFF
