module
public import ZeroAverageGFF.SpatialMarkov

/-! # Comparison of the exit weights of the inner box and a half-space -/

@[expose] public section
noncomputable section
open Set Finset

namespace ZeroAverageGFF

variable {d : ℕ} {R : Type} [AddGroup R] [One R] [DecidableEq R]

omit [DecidableEq R] in
theorem killedIterate_mono_domain {U V : Set (Fin d → R)} (hUV : U ⊆ V)
    {f g : (Fin d → R) → ℝ} (hf : 0 ≤ f) (hfg : f ≤ g) (k : ℕ) :
    (killedStep U)^[k] f ≤ (killedStep V)^[k] g := by
  induction k with
  | zero => exact hfg
  | succ k hk =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro x
    by_cases hx : x ∈ U
    · simpa only [killedStep, indicator_of_mem hx, indicator_of_mem (hUV hx)] using
        step_mono hk x
    · rw [killedStep, indicator_of_notMem hx]
      exact killedStep_nonneg V (killed_iterate_nonneg V _ (hf.trans hfg) k) x

/-- An exit at a site exterior to the larger domain has smaller mass for
the smaller domain. -/
theorem exitWeight_mono_domain (hd : 0 < d) {U V : Set (Fin d → R)} (hUV : U ⊆ V)
    (x : Fin d → R) {y : Fin d → R} (hy : y ∉ V) :
    exitWeight U x y ≤ exitWeight V x y := by
  let f (z : Fin d → R) : ℝ := if z = y then 1 else 0
  have hind (W : Set (Fin d → R)) (hyW : y ∉ W) : Wᶜ.indicator f = f := by
    funext z
    by_cases h : z = y
    · subst z
      exact indicator_of_mem hyW _
    · simp [f, h]
  have hf : 0 ≤ f := fun z => by dsimp [f]; split <;> norm_num
  have hle (k : ℕ) : (killedStep U)^[k] f x ≤ (killedStep V)^[k] f x :=
    killedIterate_mono_domain hUV hf le_rfl k x
  have hs (W : Set (Fin d → R)) (hyW : y ∉ W) :
      Summable (fun k => (killedStep W)^[k] f x) := by
    have hm : f ≤ Wᶜ.indicator (fun _ => 1) := by
      intro z
      by_cases h : z = y
      · subst z
        rw [indicator_of_mem (show y ∈ Wᶜ from hyW)]
        simp [f]
      · exact (ite_eq_right h).trans_le (indicator_nonneg (fun _ _ => zero_le_one) z)
    have hn (k) : 0 ≤ (killedStep W)^[k] (Wᶜ.indicator (fun _ => (1 : ℝ))) x :=
      killed_iterate_nonneg W _ (indicator_nonneg fun _ _ => zero_le_one) k x
    exact Summable.of_nonneg_of_le (fun k => killed_iterate_nonneg W _ hf k x)
      (fun k => killedIterate_mono W k hm x)
      (summable_of_sum_range_le hn (exitMass_partial_le hd W x))
  change (∑' k, (killedStep U)^[k] (Uᶜ.indicator f) x) ≤
    ∑' k, (killedStep V)^[k] (Vᶜ.indicator f) x
  rw [hind U (fun h => hy (hUV h)), hind V hy]
  exact Summable.tsum_le_tsum hle (hs U (fun h => hy (hUV h))) (hs V hy)

theorem exitWeight_inner_lift {n : ℕ+} (x y : Torus d n) :
    exitWeight (torusInnerBox d n) x y =
      exitWeight (latticeInnerBox d n) (liftSite x) (liftSite y) := by
  unfold exitWeight
  rw [← atExit_inner_lift]
  congr 1
  funext z
  by_cases h : z = y
  · subst z; simp
  · simp [h, liftSite_injective.ne h]

/-- Both faces of the lattice box are contained in supporting half-spaces.
The comparison applies to any exterior site on the supporting plane. -/
theorem innerBox_exitWeight_le_halfSpace {n : ℕ+} (hd : 0 < d)
    (x y : Lattice d) (hy : y ∈ exteriorBoundary (latticeInnerBox d n)) :
    ∃ (i : Fin d) (W : Set (Lattice d)),
      (W = {z | 1 ≤ z i} ∧ y i = 0 ∨
        W = {z | z i ≤ ((n : ℕ) : ℤ) - 2} ∧ y i = ((n : ℕ) : ℤ) - 1) ∧
      exitWeight (latticeInnerBox d n) x y ≤ exitWeight W x y := by
  obtain ⟨_, i, hi | hi⟩ := lattice_inner_boundary_coordinate hy
  · refine ⟨i, {z | 1 ≤ z i}, Or.inl ⟨rfl, hi⟩, ?_⟩
    apply exitWeight_mono_domain hd (fun z hz => (hz i).1)
    change ¬ 1 ≤ y i
    omega
  · refine ⟨i, {z | z i ≤ ((n : ℕ) : ℤ) - 2}, Or.inr ⟨rfl, hi⟩, ?_⟩
    apply exitWeight_mono_domain hd (fun z hz => (hz i).2)
    change ¬ y i ≤ ((n : ℕ) : ℤ) - 2
    omega

/-- The final jump to the lower face of a lattice half-space must come
from the unique inside neighbor. -/
theorem killedStep_halfSpace_exit (i : Fin d) (y : Lattice d) (hy : y i = 0) :
    killedStep {z : Lattice d | 1 ≤ z i} (fun z => if z = y then 1 else 0) =
      fun z => (if z = y + Pi.single i 1 then 1 else 0) / (2 * (d : ℝ)) := by
  classical
  funext x
  let W : Set (Lattice d) := {z | 1 ≤ z i}
  have hxi : (y + Pi.single i (1 : ℤ) : Lattice d) i = 1 := by simp [hy]
  by_cases hx : x ∈ W
  · have hi : 1 ≤ x i := hx
    have ha (j : Fin d) : x + Pi.single j 1 ≠ y := by
      intro h
      have he := congrFun h i
      change x i + (Pi.single j (1 : ℤ) : Lattice d) i = y i at he
      by_cases hj : i = j
      · subst j
        rw [Pi.single_eq_same, hy] at he
        omega
      · rw [Pi.single_eq_of_ne hj, hy] at he
        omega
    have hs (j : Fin d) (hj : j ≠ i) : x - Pi.single j 1 ≠ y := by
      intro h
      have he := congrFun h i
      simp [Pi.sub_apply, Ne.symm hj, hy] at he
      omega
    have hh : x - Pi.single i 1 = y ↔ x = y + Pi.single i 1 := sub_eq_iff_eq_add
    change killedStep W _ x = _
    rw [killedStep, indicator_of_mem hx, step]
    simp_rw [ha, ite_false, zero_add]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hs j hj]) (by simp)]
    simp only [hh]
  · have hne : x ≠ y + Pi.single i 1 := by
      intro h
      exact hx (show 1 ≤ x i by rw [h, hxi])
    change killedStep W _ x = _
    simp [killedStep, hx, hne]

/-- The half-space exit atom equals its killed Green function at the
inside neighbor times the final-jump probability. -/
theorem exitWeight_halfSpace_eq_killedGreen (i : Fin d) (x y : Lattice d)
    (hy : y i = 0) (hx : 1 ≤ x i) :
    exitWeight {z : Lattice d | 1 ≤ z i} x y =
      killedGreen {z : Lattice d | 1 ≤ z i} x (y + Pi.single i 1) / (2 * (d : ℝ)) := by
  classical
  let W : Set (Lattice d) := {z | 1 ≤ z i}
  let f (z : Lattice d) : ℝ := if z = y then 1 else 0
  let g (z : Lattice d) : ℝ := if z = y + Pi.single i 1 then 1 else 0
  have hW : y ∉ W := by change ¬ 1 ≤ y i; omega
  have hn : y + Pi.single i 1 ∈ W := by change 1 ≤ (y + Pi.single i (1 : ℤ) : Lattice d) i; simp [hy]
  have hf : Wᶜ.indicator f = f := by
    funext z
    by_cases h : z = y
    · subst z
      exact indicator_of_mem hW _
    · simp [f, h]
  have hg : W.indicator g = g := by
    funext z
    by_cases h : z = y + Pi.single i 1
    · subst z
      exact indicator_of_mem hn _
    · simp [g, h]
  have hs : Summable (fun k : ℕ => (killedStep W)^[k] f x) := by
    have hle : f ≤ Wᶜ.indicator (fun _ => 1) := by
      intro z
      by_cases h : z = y
      · subst z
        rw [indicator_of_mem (show y ∈ Wᶜ from hW)]
        simp [f]
      · exact (ite_eq_right h).trans_le (indicator_nonneg (fun _ _ => zero_le_one) z)
    have hnon : 0 ≤ f := fun z => by dsimp [f]; split <;> norm_num
    exact Summable.of_nonneg_of_le (fun k => killed_iterate_nonneg W _ hnon k x)
      (fun k => killedIterate_mono W k hle x)
      (summable_of_sum_range_le
        (fun k => killed_iterate_nonneg W _ (indicator_nonneg fun _ _ => zero_le_one) k x)
        (exitMass_partial_le (Fin.pos i) W x))
  have h₀ : f x = 0 := by
    apply ite_eq_right
    intro h
    rw [h, hy] at hx
    omega
  change (∑' k, (killedStep W)^[k] (Wᶜ.indicator f) x) =
    (∑' k, (killedStep W)^[k] (W.indicator g) x) / _
  rw [hf, hg, hs.tsum_eq_zero_add]
  simp only [Function.iterate_zero_apply, h₀, zero_add, Function.iterate_succ_apply,
    ← tsum_div_const]
  congr 1
  funext k
  have hdiv (k : ℕ) : (killedStep W)^[k] (fun z => g z / (2 * (d : ℝ))) =
      fun z => (killedStep W)^[k] g z / (2 * (d : ℝ)) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply', ih, killedStep_div]
  have he : killedStep W f = fun z => g z / (2 * (d : ℝ)) :=
    killedStep_halfSpace_exit i y hy
  rw [he]
  exact congrFun (hdiv k) x

/-- Reflection across the coordinate plane of the lower half-space. -/
def reflectCoordinate (i : Fin d) (x : Lattice d) : Lattice d :=
  fun j => if j = i then -x j else x j

private theorem reflectCoordinate_add (i j : Fin d) (x : Lattice d) :
    reflectCoordinate i (x + Pi.single j 1) =
      (if j = i then reflectCoordinate i x - Pi.single j 1
        else reflectCoordinate i x + Pi.single j 1) := by
  ext k
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i <;> simp [reflectCoordinate, hk]; omega
  · by_cases hk : k = i
    · subst k
      simp [reflectCoordinate, hj]
    · simp [reflectCoordinate, hj, hk]

private theorem reflectCoordinate_sub (i j : Fin d) (x : Lattice d) :
    reflectCoordinate i (x - Pi.single j 1) =
      (if j = i then reflectCoordinate i x + Pi.single j 1
        else reflectCoordinate i x - Pi.single j 1) := by
  ext k
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i <;> simp [reflectCoordinate, hk]; omega
  · by_cases hk : k = i
    · subst k
      simp [reflectCoordinate, hj]
    · simp [reflectCoordinate, hj, hk]

theorem step_reflectCoordinate (i : Fin d) (f : Lattice d → ℝ) :
    step (f ∘ reflectCoordinate i) = step f ∘ reflectCoordinate i := by
  funext x
  simp only [step, Function.comp_apply, reflectCoordinate_add, reflectCoordinate_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i <;> simp [hj, add_comm]

theorem iterate_step_sub_reflectCoordinate (i : Fin d) (f : Lattice d → ℝ) (k : ℕ) :
    step^[k] (f - f ∘ reflectCoordinate i) =
      step^[k] f - step^[k] f ∘ reflectCoordinate i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih]
    rw [show ∀ (g h : Lattice d → ℝ), step (g - h) = step g - step h by
      intro g h
      funext x
      simp only [step, Pi.sub_apply, sub_add_sub_comm, Finset.sum_sub_distrib, sub_div]]
    rw [step_reflectCoordinate]

/-- The killed half-space Green function is the difference of the full
Green function and its reflected image. -/
theorem halfSpace_killedGreen_images (hd : 3 ≤ d) (i : Fin d) (x y : Lattice d)
    (hx : 1 ≤ x i) (hy : 1 ≤ y i) :
    killedGreen {z : Lattice d | 1 ≤ z i} x y =
      latticeGreen x y - latticeGreen (reflectCoordinate i x) y := by
  let W : Set (Lattice d) := {z | 1 ≤ z i}
  let f (z : Lattice d) : ℝ := if z = y then 1 else 0
  let A (k : ℕ) := step^[k] f - step^[k] f ∘ reflectCoordinate i
  have hzero (k : ℕ) (z : Lattice d) (hz : z i = 0) : A k z = 0 := by
    have he : reflectCoordinate i z = z := by
      funext j
      by_cases hj : j = i <;> simp [reflectCoordinate, hj, hz]
    simp [A, he]
  have hrec (k : ℕ) : A (k+1) = step (A k) := by
    simp only [A, ← iterate_step_sub_reflectCoordinate, Function.iterate_succ_apply']
  have hinit : W.indicator f = W.indicator (A 0) := by
    funext z
    by_cases hz : z ∈ W
    · have hn : reflectCoordinate i z ≠ y := by
        intro e
        have he := congrFun e i
        have hz' : 1 ≤ z i := hz
        simp [reflectCoordinate] at he
        omega
      simp [hz, A, f, hn]
    · simp [hz]
  have hk (k : ℕ) : (killedStep W)^[k] (W.indicator f) = W.indicator (A k) := by
    induction k with
    | zero => exact hinit
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hrec]
      funext z
      by_cases hz : z ∈ W
      · have hz' : 1 ≤ z i := hz
        have agree (u : Lattice d) (hu : 0 ≤ u i) :
            W.indicator (A k) u = A k u := by
          by_cases hu' : u ∈ W
          · exact indicator_of_mem hu' _
          · have hu'' : ¬ 1 ≤ u i := hu'
            rw [indicator_of_notMem hu', hzero k u (by omega)]
        rw [killedStep, indicator_of_mem hz, indicator_of_mem hz]
        simp only [step]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [agree, agree]
        all_goals
          simp only [Pi.add_apply, Pi.sub_apply]
          by_cases hj : i = j
          · subst j
            rw [Pi.single_eq_same]
            omega
          · rw [Pi.single_eq_of_ne hj]
            omega
      · rw [killedStep, indicator_of_notMem hz, indicator_of_notMem hz]
  change (∑' k, (killedStep W)^[k] (W.indicator f) x) = _
  simp_rw [hk, indicator_of_mem (show x ∈ W from hx), A, Pi.sub_apply, Function.comp_apply]
  exact (summable_transition hd x y).tsum_sub (summable_transition hd (reflectCoordinate i x) y)

/-- Reflecting either endpoint gives the same image term in the Green function. -/
theorem latticeGreen_reflectCoordinate (i : Fin d) (x y : Lattice d) :
    latticeGreen (reflectCoordinate i x) y = latticeGreen x (reflectCoordinate i y) := by
  have hinv : Function.Involutive (reflectCoordinate i) := by
    intro z
    funext j
    by_cases hj : j = i <;> simp [reflectCoordinate, hj]
  have iterate (k : ℕ) (f : Lattice d → ℝ) :
      step^[k] (f ∘ reflectCoordinate i) = step^[k] f ∘ reflectCoordinate i := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply', ih, step_reflectCoordinate]
  apply tsum_congr
  intro k
  let f (z : Lattice d) : ℝ := if z = y then 1 else 0
  have he : (fun z => if z = reflectCoordinate i y then (1 : ℝ) else 0) =
      f ∘ reflectCoordinate i := by
    funext z
    have e : reflectCoordinate i z = y ↔ z = reflectCoordinate i y := by
      constructor
      · intro h
        rw [← h, hinv z]
      · rintro rfl
        exact hinv y
    simp [f, e]
  change step^[k] f (reflectCoordinate i x) = _
  unfold transition
  rw [he, iterate]
  rfl

/-- Abächerli's method-of-images formula (1.9) for a lower coordinate face. -/
theorem exitWeight_halfSpace_images (hd : 3 ≤ d) (i : Fin d) (x y : Lattice d)
    (hx : 1 ≤ x i) (hy : y i = 0) :
    exitWeight {z : Lattice d | 1 ≤ z i} x y =
      (latticeGreen x (y + Pi.single i 1) -
        latticeGreen x (reflectCoordinate i (y + Pi.single i 1))) / (2 * (d : ℝ)) := by
  have h : 1 ≤ (y + Pi.single i (1 : ℤ) : Lattice d) i := by simp [hy]
  rw [exitWeight_halfSpace_eq_killedGreen i x y hy hx,
    halfSpace_killedGreen_images hd i x _ hx h, latticeGreen_reflectCoordinate]

end ZeroAverageGFF
