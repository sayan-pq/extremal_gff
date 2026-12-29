module
public import ZeroAverageGFF.ExitWeights
public import ZeroAverageGFF.CouplingEstimate
public import ZeroAverageGFF.LatticeGreenExpansion
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Decay of first-exit weights from the method of images -/

@[expose] public section
noncomputable section
open Finset Set

namespace ZeroAverageGFF
variable {d : ℕ}

private def latticeEuclidean (x : Lattice d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => (x i : ℝ))

private theorem latticeDistance_eq_dist (x y : Lattice d) :
    latticeDistance x y = dist (latticeEuclidean x) (latticeEuclidean y) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp [latticeDistance, latticeEuclidean, Real.norm_eq_abs, sq_abs]

private theorem image_distance_le (i : Fin d) (y : Lattice d) (hy : y i = 0) :
    latticeDistance y (y + Pi.single i 1) = 1 ∧
    latticeDistance y (reflectCoordinate i (y + Pi.single i 1)) = 1 := by
  have eq (z : Lattice d) (hz : ∀ j, ((y j : ℝ) - (z j : ℝ))^2 =
      if j = i then 1 else 0) : latticeDistance y z = 1 := by
    unfold latticeDistance
    simp_rw [hz]
    simp
  constructor <;> apply eq <;> intro j <;> by_cases hj : j = i
  all_goals simp [reflectCoordinate, hj, hy, Pi.add_apply]

private theorem reciprocal_power_diff {r s m : ℝ} (hm : 0 < m)
    (hr : m ≤ r) (hs : m ≤ s) (k : ℕ) :
    |1/r^k - 1/s^k| ≤ ((k : ℝ) / m^(k+1)) * |r-s| := by
  have aux (a b : ℝ) (ha : m ≤ a) (hab : a ≤ b) :
      |1/b^k - 1/a^k| ≤ ((k : ℝ) / m^(k+1)) * (b-a) := by
    let F (t : ℝ) := (t^k)⁻¹
    have deriv (t : ℝ) (ht : m ≤ t) :
        HasDerivAt F (-(k : ℝ) / t^(k+1)) t := by
      have ht' : 0 < t := hm.trans_le ht
      cases k with
      | zero => simpa [F] using (hasDerivAt_const t (1 : ℝ))
      | succ k =>
        convert ((hasDerivAt_id t).pow (k+1)).inv (pow_ne_zero _ ht'.ne') using 1
        · rfl
        · simp only [id_eq, Nat.add_sub_cancel, pow_succ t (k+1)]
          rw [pow_succ t k]
          field_simp
          change -(t^(k+1))^2 = _
          rw [pow_succ t k]
          ring
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := F) (a := a) (b := b) (C := (k : ℝ) / m^(k+1))
      (fun t ht => (deriv t (ha.trans ht.1)).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_pos (pow_pos (hm.trans_le (ha.trans ht.1)) _)]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hm _)
          (pow_le_pow_left₀ hm.le (ha.trans ht.1) _)) b (right_mem_Icc.mpr hab)
    simpa [F, Real.norm_eq_abs, one_div] using h
  rcases le_total r s with hrs | hsr
  · rw [abs_sub_comm r s, abs_of_nonneg (sub_nonneg.mpr hrs), abs_sub_comm (1/r^k)]
    exact aux r s hr hrs
  · rw [abs_of_nonneg (sub_nonneg.mpr hsr)]
    exact aux s r hs hsr

theorem exitWeight_le_one (hd : 0 < d) (V : Set (Lattice d)) (x y : Lattice d)
    (hx : x ∈ V) : exitWeight V x y ≤ 1 := by
  exact (le_abs_self _).trans (abs_atExit_le hd V x hx _ zero_lt_one
    (fun z _ => by split <;> norm_num))

/-- Abächerli's half-space exit estimate (1.5), obtained by applying the
Green expansion to the two images in (1.9). -/
theorem exitWeight_halfSpace_decay (hd : 3 ≤ d) :
    ∃ C > 0, ∀ (i : Fin d) (x y : Lattice d), 1 ≤ x i → y i = 0 →
      exitWeight {z : Lattice d | 1 ≤ z i} x y ≤ C / latticeDistance x y ^ (d-1) := by
  obtain ⟨R, A, B, hA, hB, hG⟩ :=
    green_expansion_of_lazy_lattice_gaussian_comparison (e := 1/2)
      (by norm_num) (by norm_num) (lazyLatticeGaussianComparison (by norm_num) (by norm_num)) d hd
  let D : ℝ := A * (d-2 : ℕ) * 2^d + 2*B*2^d
  let N : ℝ := 2 * (R : ℝ) + 2
  have hN : 0 < N := by dsimp [N]; positivity
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  refine ⟨N^(d-1) + D/(2*d), by dsimp [D]; positivity, ?_⟩
  intro i x y hx hy
  let u := y + Pi.single i 1
  let v := reflectCoordinate i u
  let r := latticeDistance x y
  let a := latticeDistance x u
  let b := latticeDistance x v
  have hxy : x ≠ y := by intro h; rw [h, hy] at hx; omega
  have hr := latticeDistance_pos hxy
  by_cases hlarge : N ≤ r
  · obtain ⟨hu, hv⟩ := image_distance_le i y hy
    have hr2 : 2 ≤ r := by dsimp [N] at hlarge; linarith [Nat.cast_nonneg (α := ℝ) R]
    have dd (z : Lattice d) (hz : latticeDistance y z = 1) :
        latticeDistance x z ≤ r+1 ∧ r ≤ latticeDistance x z + 1 := by
      dsimp only [r]
      simp only [latticeDistance_eq_dist] at hz ⊢
      constructor
      · simpa [hz] using dist_triangle (latticeEuclidean x) (latticeEuclidean y) (latticeEuclidean z)
      · simpa [dist_comm (latticeEuclidean z) (latticeEuclidean y), hz] using
          dist_triangle (latticeEuclidean x) (latticeEuclidean z) (latticeEuclidean y)
    have da := dd u hu
    have db := dd v hv
    have ha : r/2 ≤ a := by linarith only [hr2, da.2]
    have hb : r/2 ≤ b := by linarith only [hr2, db.2]
    have hab : |a-b| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [da.1, da.2, db.1, db.2]
    have expan (z : Lattice d) (hz : r/2 ≤ latticeDistance x z) :
        |latticeGreen x z - A / latticeDistance x z ^ (d-2)| ≤
          B / latticeDistance x z ^ d := by
      rw [← latticeGreen_zero_sub, ← latticeDistance_zero_sub]
      have he : r/2 ≤ latticeDistance 0 (z-x) := (latticeDistance_zero_sub x z).symm ▸ hz
      apply hG
      · dsimp [N] at hlarge
        linarith only [hlarge, he]
      · intro h
        rw [h] at he
        have hzero : latticeDistance (0 : Lattice d) 0 = 0 := by simp [latticeDistance]
        linarith only [he, hr2, hzero]
    have e₁ := expan u ha
    have e₂ := expan v hb
    have hmin : 0 < r/2 := by positivity
    have hdiff := (reciprocal_power_diff hmin ha hb (d-2)).trans
      (mul_le_mul_of_nonneg_left hab (by positivity))
    have hpow : (d-2)+1 = d-1 := by omega
    rw [hpow] at hdiff
    have herr (s : ℝ) (hs : r/2 ≤ s) : B / s^d ≤ B*2^d / r^(d-1) := by
      calc
        _ ≤ B / (r/2)^d :=
          div_le_div_of_nonneg_left hB (pow_pos hmin _) (pow_le_pow_left₀ hmin.le hs _)
        _ = B*2^d / r^d := by rw [div_pow, div_div_eq_mul_div]
        _ ≤ _ := by
          apply div_le_div_of_nonneg_left (by positivity) (pow_pos hr _)
          exact pow_le_pow_right₀ (by linarith only [hr2]) (by omega)
    have hmain : |A / a^(d-2) - A / b^(d-2)| ≤
        A * (d-2 : ℕ) * 2^d / r^(d-1) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, abs_mul, abs_of_pos hA]
      simp only [one_div] at hdiff
      apply (mul_le_mul_of_nonneg_left hdiff hA.le).trans
      rw [div_pow, div_div_eq_mul_div]
      rw [show A * ((↑(d-2) * 2^(d-1) / r^(d-1)) * 2) =
        A * ↑(d-2) * (2^(d-1)*2) / r^(d-1) by ring]
      rw [← pow_succ, show d-1+1 = d by omega]
    have hGdiff : latticeGreen x u - latticeGreen x v ≤ D / r^(d-1) := by
      have h₁ := (abs_le.mp (e₁.trans (herr a ha))).2
      have h₂ := (abs_le.mp (e₂.trans (herr b hb))).1
      have h₃ := (abs_le.mp hmain).2
      dsimp only [D]
      rw [add_div]
      dsimp only [a, b] at h₃
      rw [show 2*B*2^d / r^(d-1) = 2 * (B*2^d / r^(d-1)) by ring]
      linarith only [h₁, h₂, h₃]
    rw [exitWeight_halfSpace_images hd i x y hx hy]
    change (latticeGreen x u - latticeGreen x v) / (2*(d : ℝ)) ≤
      (N^(d-1) + D/(2*d)) / r^(d-1)
    apply (div_le_div_of_nonneg_right hGdiff (show 0 ≤ 2 * (d : ℝ) by positivity)).trans
    rw [div_right_comm, add_div (N^(d-1))]
    exact le_add_of_nonneg_left (show 0 ≤ N^(d-1) / r^(d-1) by positivity)
  · have hm : r^(d-1) ≤ N^(d-1) := pow_le_pow_left₀ hr.le (le_of_not_ge hlarge) _
    apply (exitWeight_le_one (by omega : 0 < d) _ _ _ hx).trans
    apply (le_div_iff₀ (pow_pos hr _)).mpr
    rw [one_mul]
    exact hm.trans (le_add_of_nonneg_right (by dsimp [D]; positivity))

private theorem exitWeight_preimage (e : Lattice d → Lattice d) (he : Function.Injective e)
    (hs : ∀ f : Lattice d → ℝ, step (f ∘ e) = step f ∘ e)
    (V : Set (Lattice d)) (x y : Lattice d) :
    exitWeight (e ⁻¹' V) x y = exitWeight V (e x) (e y) := by
  have hind (W : Set (Lattice d)) (f : Lattice d → ℝ) :
      (e ⁻¹' W).indicator (f ∘ e) = (W.indicator f) ∘ e := by
    funext z
    by_cases hz : e z ∈ W <;> simp [hz]
  have hk (f : Lattice d → ℝ) (k : ℕ) :
      (killedStep (e ⁻¹' V))^[k] (f ∘ e) = (killedStep V)^[k] f ∘ e := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply', ih, killedStep, hs, hind]
  have hd : (fun z => if z = y then (1 : ℝ) else 0) =
      (fun z => if z = e y then (1 : ℝ) else 0) ∘ e := by
    funext z
    simp [he.eq_iff]
  unfold exitWeight atExit
  rw [hd, ← Set.preimage_compl, hind]
  simp only [hk, Function.comp_apply]

/-- The lattice-box estimate follows by comparison with a supporting
half-space, reflecting and translating an upper face to the lower face. -/
theorem lattice_inner_exitWeight_decay (hd : 3 ≤ d) :
    ∃ C > 0, ∀ (n : ℕ+) (x y : Lattice d), x ∈ latticeInnerBox d n →
      y ∈ exteriorBoundary (latticeInnerBox d n) →
      exitWeight (latticeInnerBox d n) x y ≤ C / latticeDistance x y ^ (d-1) := by
  obtain ⟨C, hC, h⟩ := exitWeight_halfSpace_decay hd
  refine ⟨C, hC, fun n x y hx hy => ?_⟩
  obtain ⟨i, W, hW, hle⟩ := innerBox_exitWeight_le_halfSpace (by omega) x y hy
  apply hle.trans
  rcases hW with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
  · exact h i x y (hx i).1 hi
  · let t : Lattice d := Pi.single i (((n : ℕ) : ℤ)-1)
    let e (z : Lattice d) := reflectCoordinate i z + t
    have hEi (z : Lattice d) : e z i = ((n : ℕ) : ℤ)-1-z i := by
      simp [e, t, reflectCoordinate]
      ring
    have inj : Function.Injective e := by
      intro a b hab
      have he := add_right_cancel hab
      funext j
      have hh := congrFun he j
      by_cases hj : j = i <;> simpa [reflectCoordinate, hj] using hh
    have hstep (f : Lattice d → ℝ) : step (f ∘ e) = step f ∘ e := by
      have trans (g : Lattice d → ℝ) :
          step (fun z => g (z+t)) = fun z => step g (z+t) := by
        funext z
        simp only [step, add_right_comm _ _ t, sub_add_eq_add_sub]
      change step ((fun z => f (z+t)) ∘ reflectCoordinate i) = _
      rw [step_reflectCoordinate, trans]
      rfl
    have hset : {z : Lattice d | z i ≤ ((n : ℕ) : ℤ)-2} =
        e ⁻¹' {z : Lattice d | 1 ≤ z i} := by
      ext z
      change z i ≤ ((n : ℕ) : ℤ)-2 ↔ 1 ≤ e z i
      rw [hEi]
      omega
    have hdist : latticeDistance (e x) (e y) = latticeDistance x y := by
      unfold latticeDistance
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = i <;> simp [e, reflectCoordinate, hj, Pi.add_apply]; ring
    rw [hset, exitWeight_preimage e inj hstep, ← hdist]
    apply h i
    · rw [hEi]
      have hh := (hx i).2
      omega
    · rw [hEi, hi, sub_self]

theorem liftSite_mem_exteriorBoundary {n : ℕ+} {y : Torus d n}
    (hy : y ∈ exteriorBoundary (torusInnerBox d n)) :
    liftSite y ∈ exteriorBoundary (latticeInnerBox d n) := by
  obtain ⟨hout, x, hx, i, hstep⟩ := hy
  refine ⟨hout, liftSite x, hx, i, ?_⟩
  rcases hstep with rfl | rfl
  · exact Or.inl (liftSite_add_inner hx i)
  · exact Or.inr (liftSite_sub_inner hx i)

/-- The lift identifies the torus exit atom with the lattice exit atom
and preserves the exit bound on the box. -/
theorem torus_inner_exitWeight_decay (hd : 3 ≤ d) :
    ∃ C > 0, ∀ (n : ℕ+) (x y : Torus d n), x ∈ torusInnerBox d n →
      y ∈ exteriorBoundary (torusInnerBox d n) →
      exitWeight (torusInnerBox d n) x y ≤
        C / latticeDistance (liftSite x) (liftSite y) ^ (d-1) := by
  obtain ⟨C, hC, h⟩ := lattice_inner_exitWeight_decay hd
  refine ⟨C, hC, fun n x y hx hy => ?_⟩
  rw [exitWeight_inner_lift]
  exact h n _ _ hx (liftSite_mem_exteriorBoundary hy)

/-- The interior cutoff separates the lifted site from every lattice face
by at least half the cutoff width. -/
theorem interior_lattice_boundary_distance {n : ℕ+} {x : Torus d n}
    (hx : interior x) {y : Lattice d} (hy : y ∈ exteriorBoundary (latticeInnerBox d n)) :
    ((n : ℕ) : ℝ)^(3/4 : ℝ) / 2 ≤ latticeDistance (liftSite x) y := by
  obtain ⟨_, i, hi⟩ := lattice_inner_boundary_coordinate hy
  let s := ((n : ℕ) : ℝ)^(3/4 : ℝ)
  have hdist : |((liftSite x) i : ℝ) - (y i : ℝ)| ≤ latticeDistance (liftSite x) y := by
    unfold latticeDistance
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j =>
      (((liftSite x) j : ℝ) - (y j : ℝ))^2) (fun _ _ => sq_nonneg _) (mem_univ i))
  have hxi := hx i
  change s < ((x i).val : ℝ) ∧ ((x i).val : ℝ) ≤ (n : ℕ) - s at hxi
  have hxi' : ((liftSite x) i : ℝ) = ((x i).val : ℝ) := by simp [liftSite]
  rcases hi with hi | hi
  · have hy' : (y i : ℝ) = 0 := by exact_mod_cast hi
    have hs : 0 ≤ s := by dsimp [s]; positivity
    rw [hxi', hy', sub_zero, abs_of_nonneg (Nat.cast_nonneg _)] at hdist
    linarith only [hxi.1, hdist, hs]
  · have hy' : (y i : ℝ) = (n : ℕ) - 1 := by exact_mod_cast hi
    have hh := (interior_mem_innerBox hx i).2
    have hh' : ((liftSite x) i : ℝ) ≤ (n : ℕ) - 2 := by exact_mod_cast hh
    rw [abs_sub_comm, hy', hxi'] at hdist
    have hsep : 1 ≤ ((n : ℕ) : ℝ) - 1 - ((x i).val : ℝ) := by linarith only [hh', hxi']
    rw [abs_of_nonneg (by linarith only [hsep])] at hdist
    linarith only [hxi.2, hsep, hdist]

end ZeroAverageGFF
