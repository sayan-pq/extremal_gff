module
public import ZeroAverageGFF.LatticeExit
public import ZeroAverageGFF.LazyLattice
public import ZeroAverageGFF.GaussianTail
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SumIntegralComparisons
public import ZeroAverageGFF.MidpointEstimate

/-! # From lattice Green asymptotics to the off-diagonal bounds -/

@[expose] public section
noncomputable section
open Finset
open scoped Topology

namespace ZeroAverageGFF
variable {d : ℕ}

private def LatticeNeighbor (x y : Lattice d) : Prop :=
  ∃ i : Fin d, y = x + Pi.single i 1 ∨ y = x - Pi.single i 1

private theorem latticeNeighbor_connected (x y : Lattice d) :
    Relation.ReflTransGen LatticeNeighbor x y := by
  classical
  have coord (a : Lattice d) (i : Fin d) (k : ℤ) :
      Relation.ReflTransGen LatticeNeighbor a (a + k • Pi.single i 1) := by
    induction k using Int.induction_on with
    | zero => simpa using (Relation.ReflTransGen.refl (r := LatticeNeighbor) (a := a))
    | succ k hk =>
      rw [add_zsmul, one_zsmul, ← add_assoc]
      exact hk.tail ⟨i, Or.inl rfl⟩
    | pred k hk =>
      rw [sub_zsmul, one_zsmul, ← add_assoc, ← sub_eq_add_neg]
      exact hk.tail ⟨i, Or.inr rfl⟩
  let v := y - x
  have paths (s : Finset (Fin d)) :
      Relation.ReflTransGen LatticeNeighbor x (x + ∑ i ∈ s, v i • Pi.single i 1) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Relation.ReflTransGen.refl (r := LatticeNeighbor) (a := x))
    | insert i s hi ih =>
      rw [sum_insert hi, add_comm (v i • _), ← add_assoc]
      exact ih.trans (coord _ i (v i))
  have hv : (∑ i : Fin d, v i • Pi.single i (1 : ℤ)) = v := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simpa only [hv, v, add_sub_cancel] using paths univ

theorem latticeGreen_pos (hd : 3 ≤ d) (x y : Lattice d) : 0 < latticeGreen x y := by
  have path := latticeNeighbor_connected x y
  have hit : ∃ k, 0 < transition k x y := by
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, by simp⟩
    | @head a b hab _ ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨i, hi⟩ := hab
      refine ⟨k+1, ?_⟩
      rw [transition_succ]
      unfold step
      have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      apply div_pos _ (by positivity)
      refine sum_pos' (fun j _ => add_nonneg (transition_nonneg _ _ _) (transition_nonneg _ _ _))
        ⟨i, mem_univ _, ?_⟩
      rcases hi with rfl | rfl
      · exact add_pos_of_pos_of_nonneg hk (transition_nonneg _ _ _)
      · exact add_pos_of_nonneg_of_pos (transition_nonneg _ _ _) hk
  obtain ⟨k, hk⟩ := hit
  exact (summable_transition hd x y).tsum_pos (fun i => transition_nonneg i x y) k hk


theorem latticeDistance_pos {x y : Lattice d} (hne : x ≠ y) :
    0 < latticeDistance x y := by
  classical
  unfold latticeDistance
  apply Real.sqrt_pos_of_pos
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hne (funext h)
  apply sum_pos' (fun _ _ => sq_nonneg _)
  refine ⟨i, mem_univ _, sq_pos_of_ne_zero ?_⟩
  exact sub_ne_zero.mpr (by exact_mod_cast hi)

theorem latticeDistance_zero_sub (x y : Lattice d) :
    latticeDistance 0 (y - x) = latticeDistance x y := by
  unfold latticeDistance
  congr 1
  apply sum_congr rfl
  intro i _
  simp [Pi.sub_apply, Int.cast_sub]

theorem latticeGreen_zero_sub (x y : Lattice d) :
    latticeGreen 0 (y - x) = latticeGreen x y := by
  exact tsum_congr fun k => by
    simpa only [zero_add, sub_add_cancel] using (transition_translate k 0 (y-x) x).symm

/-- The asymptotic estimate controls the weighted kernel outside a finite box.
The finitely many remaining positive values can be incorporated into the constants. -/
theorem lemma_2_4_of_asymptotic_bounds
    (h : ∀ d : ℕ, 3 ≤ d → ∃ (R : ℕ) (a b : ℝ), 0 < a ∧ a ≤ b ∧
      ∀ z : Lattice d, (R : ℝ) ≤ latticeDistance 0 z →
        a ≤ latticeGreen 0 z * latticeDistance 0 z ^ (d-2) ∧
        latticeGreen 0 z * latticeDistance 0 z ^ (d-2) ≤ b) :
    Lemma24 := by
  intro d hd
  classical
  obtain ⟨R, a, b, ha, hab, hf⟩ := h d hd
  let W (z : Lattice d) := latticeGreen 0 z * latticeDistance 0 z ^ (d-2)
  let S : Finset (Lattice d) := (Fintype.piFinset fun _ : Fin d => Icc (-(R : ℤ)) (R : ℤ)).filter (· ≠ 0)
  let V := insert a (insert b (S.image W))
  have hV : V.Nonempty := ⟨a, mem_insert_self _ _⟩
  have hpos (w : ℝ) (hw : w ∈ V) : 0 < w := by
    simp only [V, mem_insert, mem_image] at hw
    rcases hw with rfl | rfl | ⟨z, hz, rfl⟩
    · exact ha
    · exact ha.trans_le hab
    · exact mul_pos (latticeGreen_pos hd _ _)
        (pow_pos (latticeDistance_pos (Ne.symm (mem_filter.mp hz).2)) _)
  refine ⟨V.inf' hV id, V.sup' hV id, (lt_inf'_iff _).mpr hpos,
    (inf'_le id (mem_insert_self ..)).trans (le_sup' id (mem_insert_self ..)), ?_⟩
  intro x y hxy
  let z := y - x
  have hz : z ≠ 0 := fun hh => hxy (sub_eq_zero.mp hh).symm
  have hw : V.inf' hV id ≤ W z ∧ W z ≤ V.sup' hV id := by
    by_cases hr : (R : ℝ) ≤ latticeDistance 0 z
    · exact ⟨(inf'_le id (mem_insert_self ..)).trans (hf z hr).1,
        (hf z hr).2.trans (le_sup' id (mem_insert_of_mem (mem_insert_self ..)))⟩
    · have hm : W z ∈ V := by
        apply mem_insert_of_mem
        apply mem_insert_of_mem
        apply mem_image_of_mem W
        refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hz⟩
        apply mem_Icc.mpr
        have hi : (z i : ℝ)^2 ≤ ∑ j, ((0 : Lattice d) j - z j : ℝ)^2 := by
          simpa using single_le_sum (f := fun j : Fin d => (-(z j : ℝ))^2)
            (fun _ _ => sq_nonneg _) (mem_univ i)
        have hs := Real.sq_sqrt (show 0 ≤ ∑ j, ((0 : Lattice d) j - z j : ℝ)^2 from
          sum_nonneg fun _ _ => sq_nonneg _)
        change latticeDistance 0 z ^ 2 = _ at hs
        rw [← hs] at hi
        have hd0 : 0 ≤ latticeDistance 0 z := Real.sqrt_nonneg _
        have hb : |(z i : ℝ)| ≤ latticeDistance 0 z := by
          rw [← sq_abs] at hi
          exact le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) hd0 hi
        have hc := hb.trans (le_of_lt (lt_of_not_ge hr))
        exact ⟨by exact_mod_cast (abs_le.mp hc).1, by exact_mod_cast (abs_le.mp hc).2⟩
      exact ⟨inf'_le id hm, le_sup' id hm⟩
  have hp := pow_pos (latticeDistance_pos hxy) (d-2)
  change _ ≤ latticeGreen 0 (y-x) * latticeDistance 0 (y-x) ^ (d-2) ∧
    latticeGreen 0 (y-x) * latticeDistance 0 (y-x) ^ (d-2) ≤ _ at hw
  rw [latticeGreen_zero_sub, latticeDistance_zero_sub] at hw
  exact ⟨(div_le_iff₀ hp).mpr hw.1, (le_div_iff₀ hp).mpr hw.2⟩


/-- Converts the Green expansion with an error of order distance to the power
`-d` into the two-sided estimate used in the paper. -/
theorem lemma_2_4_of_green_expansion
    (h : ∀ d : ℕ, 3 ≤ d → ∃ (R : ℕ) (A B : ℝ), 0 < A ∧ 0 ≤ B ∧
      ∀ z : Lattice d, (R : ℝ) ≤ latticeDistance 0 z → z ≠ 0 →
        |latticeGreen 0 z - A / latticeDistance 0 z ^ (d-2)| ≤
          B / latticeDistance 0 z ^ d) :
    Lemma24 := by
  apply lemma_2_4_of_asymptotic_bounds
  intro d hd
  obtain ⟨R, A, B, hA, hB, he⟩ := h d hd
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (2 * B / A))
  refine ⟨R+N, A/2, 3*A/2, by positivity, by linarith, ?_⟩
  intro z hz
  let r := latticeDistance 0 z
  have hR : (R : ℝ) ≤ r := by
    push_cast at hz
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hNr : (N : ℝ) ≤ r := by
    push_cast at hz
    linarith [Nat.cast_nonneg (α := ℝ) R]
  have hr : 1 < r := ((le_max_left _ _).trans_lt hN).trans_le hNr
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp [r, latticeDistance] at hr
    linarith
  have hp : 0 < r ^ (d-2) := pow_pos (by linarith) _
  have ht : 2 * B / A ≤ r := ((le_max_right _ _).trans_lt hN).le.trans hNr
  have hbr : B ≤ (A/2) * r^2 := by
    have hb' := (div_le_iff₀ hA).mp ht
    have hs : r ≤ r^2 := by nlinarith [mul_nonneg (show 0 ≤ r by linarith) (show 0 ≤ r-1 by linarith)]
    nlinarith only [hb', mul_le_mul_of_nonneg_left hs hA.le]
  have hm := mul_le_mul_of_nonneg_right (he z hR hz0) hp.le
  change |latticeGreen 0 z - A / r ^ (d-2)| * r ^ (d-2) ≤
    B / r ^ d * r ^ (d-2) at hm
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, sub_mul, div_mul_cancel₀ _ hp.ne'] at hm
  have hpow : r ^ d = r ^ (d-2) * r^2 := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow] at hm
  have hq : B / (r ^ (d-2) * r^2) * r ^ (d-2) = B / r^2 := by
    field_simp
  rw [hq] at hm
  have habs := abs_le.mp (hm.trans ((div_le_iff₀ (by positivity : 0 < r^2)).mpr hbr))
  change _ ≤ latticeGreen 0 z * r ^ (d-2) ∧ latticeGreen 0 z * r ^ (d-2) ≤ _
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩


open MeasureTheory Set in
/-- The integral of the Gaussian approximation in the Green expansion. -/
theorem integral_green_gaussian_profile {b r : ℝ} (hb : 1 < b) (hr : 0 < r) :
    (∫ t : ℝ in Ioi 0, t ^ (-b) * Real.exp (-r / t)) =
      (1 / r) ^ (b-1) * Real.Gamma (b-1) := by
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr hb) hr]
  rw [← integral_comp_rpow_Ioi _ (p := -1) (by norm_num)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht0 : 0 < t := ht
  simp only [Real.rpow_neg_one, abs_neg, abs_one, one_mul, smul_eq_mul]
  rw [show t⁻¹ ^ (-b) = t ^ b by rw [← Real.rpow_neg_one t, ← Real.rpow_mul ht0.le]; congr 1; ring,
    ← mul_assoc, ← Real.rpow_add ht0]
  congr 2
  · ring
  · rw [div_inv_eq_mul, neg_mul]


private theorem hasDerivAt_green_exponential (r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => Real.exp (-r/u))
      (Real.exp (-r/t) * (r * t ^ (-2 : ℝ))) t := by
  convert (((hasDerivAt_const t (-r)).div (hasDerivAt_id t) ht.ne').exp) using 1
  · rfl
  · rw [Real.rpow_neg ht.le, Real.rpow_two]
    simp
    field_simp

private theorem hasDerivAt_green_profile (b r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => u ^ (-b) * Real.exp (-r / u))
      ((-b * t ^ (-b-1) + r * t ^ (-b-2)) * Real.exp (-r/t)) t := by
  have he := hasDerivAt_green_exponential r ht
  convert (Real.hasDerivAt_rpow_const (p := -b) (Or.inl ht.ne')).mul he using 1
  rw [show -b-2 = -b + (-2) by ring, Real.rpow_add ht]
  ring

theorem iteratedDeriv_two_green_profile (b r : ℝ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2 (fun u : ℝ => u ^ (-b) * Real.exp (-r/u)) t =
      (b*(b+1) * t ^ (-b-2) - 2*r*(b+1) * t ^ (-b-3) + r^2 * t ^ (-b-4)) *
        Real.exp (-r/t) := by
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  have he := hasDerivAt_green_exponential r ht
  have heq : deriv (fun u : ℝ => u ^ (-b) * Real.exp (-r/u)) =ᶠ[𝓝 t]
      (fun u => (-b * u ^ (-b-1) + r * u ^ (-b-2)) * Real.exp (-r/u)) := by
    filter_upwards [show ∀ᶠ u in 𝓝 t, u ∈ Set.Ioi (0 : ℝ) from IsOpen.mem_nhds isOpen_Ioi ht] with u hu
    exact (hasDerivAt_green_profile b r hu).deriv
  rw [heq.deriv_eq]
  have hd := ((((Real.hasDerivAt_rpow_const (p := -b-1) (Or.inl ht.ne')).const_mul (-b)).add
      ((Real.hasDerivAt_rpow_const (p := -b-2) (Or.inl ht.ne')).const_mul r)).mul he).deriv
  refine hd.trans ?_
  rw [show -b-1-1 = -b-2 by ring, show -b-2-1 = -b-3 by ring,
    show -b-3 = (-b-1)+(-2) by ring, show -b-4 = (-b-2)+(-2) by ring]
  simp only [Pi.add_apply, Real.rpow_add ht]
  ring


/-- Uniform second-derivative bound on the unit cells above the cutoff
`sqrt r`, as used in the Gaussian-profile Riemann sum. -/
theorem green_profile_second_derivative_cell_bound {b r n t : ℝ}
    (hb : 1 < b) (hr : 0 ≤ r) (hn : 1 ≤ n) (hrn : r ≤ n^2)
    (ht : t ∈ Set.Icc (n-1/2) (n+1/2)) :
    |iteratedDeriv 2 (fun u : ℝ => u ^ (-b) * Real.exp (-r/u)) t| ≤
      Real.exp 1 * (2 : ℝ) ^ (b+4) * (b*(b+1) + (b+1) + 1) *
        (n ^ (-b-2) * (1 + (r/n)^2) * Real.exp (-r/n)) := by
  have hn0 : 0 < n := by linarith
  have ht0 : 0 < t := by linarith [ht.1]
  have hpow (j : ℝ) (hj : 0 ≤ j) (hj' : j ≤ 4) :
      t ^ (-b-j) ≤ (2 : ℝ) ^ (b+4) * n ^ (-b-j) := by
    calc
      _ ≤ (n/2) ^ (-b-j) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [ht.1]) (by linarith)
      _ = (2 : ℝ) ^ (b+j) * n ^ (-b-j) := by
        rw [Real.div_rpow hn0.le (by norm_num), div_eq_inv_mul,
          show -b-j = -(b+j) by ring, Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), inv_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)
  have he : Real.exp (-r/t) ≤ Real.exp 1 * Real.exp (-r/n) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    simp only [neg_div]
    apply (div_le_div_of_nonneg_left hr ht0 (show t ≤ n+1/2 from ht.2)
      |> neg_le_neg : -(r/t) ≤ -(r/(n+1/2))).trans
    have hn1 : 0 < n+1/2 := by positivity
    rw [← neg_div]
    apply (div_le_iff₀ hn1).mpr
    field_simp
    nlinarith only [hrn, sq_nonneg n, hn0]
  let K := (2 : ℝ) ^ (b+4)
  let p := n ^ (-b-2)
  let q := r/n
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have h3 : n ^ (-b-3) = p / n := by
    dsimp [p]
    rw [show -b-3 = (-b-2)+(-1) by ring, Real.rpow_add hn0, Real.rpow_neg_one, div_eq_mul_inv]
  have h4 : n ^ (-b-4) = p / n^2 := by
    dsimp [p]
    rw [show -b-4 = (-b-2)+(-2) by ring, Real.rpow_add hn0, Real.rpow_neg hn0.le,
      Real.rpow_two, div_eq_mul_inv]
  have h2t := hpow 2 (by norm_num) (by norm_num)
  have h3t := hpow 3 (by norm_num) (by norm_num)
  have h4t := hpow 4 (by norm_num) (by norm_num)
  rw [h3] at h3t
  rw [h4] at h4t
  have hc₀ : 0 ≤ b*(b+1) := by positivity
  have hc₁ : 0 ≤ 2*r*(b+1) := by positivity
  rw [iteratedDeriv_two_green_profile b r ht0, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ (b*(b+1)*t^(-b-2) + 2*r*(b+1)*t^(-b-3) + r^2*t^(-b-4)) *
        Real.exp (-r/t) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]))
        (le_of_eq (abs_of_nonneg (by positivity))))
    _ ≤ (b*(b+1)*(K*p) + 2*r*(b+1)*(K*(p/n)) + r^2*(K*(p/n^2))) *
        (Real.exp 1 * Real.exp (-r/n)) := by
      exact mul_le_mul (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h2t hc₀)
        (mul_le_mul_of_nonneg_left h3t hc₁)) (mul_le_mul_of_nonneg_left h4t (sq_nonneg _)))
        he (Real.exp_nonneg _) (by positivity)
    _ = (K*p*(b*(b+1) + 2*(b+1)*q + q^2)) *
        (Real.exp 1 * Real.exp (-r/n)) := by
      dsimp [q]
      field_simp
    _ ≤ _ := by
      have hq' : 2*q ≤ 1+q^2 := by nlinarith only [sq_nonneg (q-1)]
      have hpoly : b*(b+1) + 2*(b+1)*q + q^2 ≤
          (b*(b+1)+(b+1)+1)*(1+q^2) := by
        nlinarith only [mul_le_mul_of_nonneg_left hq' (show 0 ≤ b+1 by linarith),
          mul_nonneg hc₀ (sq_nonneg q)]
      calc
        _ ≤ (K*p*((b*(b+1)+(b+1)+1)*(1+q^2))) *
            (Real.exp 1 * Real.exp (-r/n)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (mul_nonneg hK hp))
            (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
        _ = _ := by dsimp [K, p, q]; ring


open MeasureTheory Set in
theorem green_profile_midpoint_tail {b r : ℝ} {k : ℕ}
    (hb : 1 < b) (hr : 0 ≤ r) (hk : 0 < k) (hkr : r ≤ (k : ℝ)^2) :
    let f (t : ℝ) := t ^ (-b) * Real.exp (-r/t)
    let C := Real.exp 1 * (2 : ℝ) ^ (b+4) * (b*(b+1) + (b+1) + 1)
    |(∑' j : ℕ, f (k+j)) - ∫ t in Ioi ((k : ℝ)-1/2), f t| ≤
      ∑' j : ℕ, C * ((k+j : ℝ) ^ (-b-2) * (1+(r/(k+j : ℝ))^2) *
        Real.exp (-r/(k+j : ℝ))) / 24 := by
  dsimp only
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn (j : ℕ) : (1 : ℝ) ≤ k+j := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hnonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ t ^ (-b) * Real.exp (-r/t) := by positivity
  have hExp (t : ℝ) (ht : 0 ≤ t) : Real.exp (-r/t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) ht)
  have hsum (a : ℝ) (ha : a < -1) : Summable (fun j : ℕ => (k+j : ℝ)^a) := by
    simpa only [Nat.cast_add, add_comm] using
      (summable_nat_add_iff k).mpr (Real.summable_nat_rpow.mpr ha)
  apply tsum_midpoint_error_le (k : ℝ)
    (f := fun t => t ^ (-b) * Real.exp (-r/t))
    (bound := fun t => Real.exp 1 * (2 : ℝ) ^ (b+4) * (b*(b+1) + (b+1) + 1) *
      (t ^ (-b-2) * (1 + (r/t)^2) * Real.exp (-r/t)))
  · intro j t ht
    have ht0 : 0 < t := by linarith [ht.1, hn j]
    exact ((Real.contDiffAt_rpow_const_of_ne ht0.ne').mul
      ((contDiffAt_const.div contDiffAt_id ht0.ne').exp)).contDiffWithinAt
  · intro j t ht
    exact green_profile_second_derivative_cell_bound hb hr (hn j)
      (hkr.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) j])) ht
  · apply (integrableOn_Ioi_rpow_of_lt (show -b < -1 by linarith)
      (show 0 < (k : ℝ)-1/2 by linarith)).mono'
    · exact Measurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := by linarith [mem_Ioi.mp ht]
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg t ht0)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht0 _) (hExp t ht0)
  · apply Summable.of_nonneg_of_le (fun j => hnonneg _ (by linarith [hn j])) _
      (hsum (-b) (by linarith))
    intro j
    exact mul_le_of_le_one_right (by positivity) (hExp _ (by linarith [hn j]))
  · let C := Real.exp 1 * (2 : ℝ) ^ (b+4) * (b*(b+1) + (b+1) + 1)
    have hC : 0 ≤ C := by dsimp [C]; positivity
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _
      ((hsum (-b-2) (by linarith)).mul_left (C*(1+r^2)/24))
    intro j
    have hq : r / (k+j : ℝ) ≤ r := div_le_self hr (hn j)
    have hq0 : 0 ≤ r / (k+j : ℝ) := div_nonneg hr (by linarith [hn j])
    have hp : (r / (k+j : ℝ))^2 ≤ r^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hq) (add_nonneg hr hq0)]
    have hle : ((k+j : ℝ) ^ (-b-2) * (1+(r/(k+j : ℝ))^2) *
        Real.exp (-r/(k+j : ℝ))) ≤ (k+j : ℝ) ^ (-b-2) * (1+r^2) :=
      (mul_le_of_le_one_right (by positivity) (hExp _ (by linarith [hn j]))).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    calc
      _ ≤ C * ((k+j : ℝ) ^ (-b-2) * (1+r^2)) / 24 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hC) (by norm_num)
      _ = _ := by ring


/-- On a right unit interval, the Gaussian profile at the left endpoint
is bounded by a fixed multiple of its value throughout the interval. -/
theorem green_profile_sample_le {b r n t : ℝ}
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hn : 1 ≤ n) (ht : t ∈ Set.Icc n (n+1)) :
    n ^ (-b) * Real.exp (-r/n) ≤ (2 : ℝ)^b * (t ^ (-b) * Real.exp (-r/t)) := by
  have hn0 : 0 < n := by linarith
  have ht0 : 0 < t := hn0.trans_le ht.1
  have hpow : n ^ (-b) ≤ (2 : ℝ)^b * t ^ (-b) := by
    calc
      _ ≤ (t/2) ^ (-b) := Real.rpow_le_rpow_of_nonpos (by positivity)
        (by linarith [ht.2]) (neg_nonpos.mpr hb)
      _ = _ := by
        rw [Real.div_rpow ht0.le (by norm_num), div_eq_inv_mul,
          Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), inv_inv]
  have he : Real.exp (-r/n) ≤ Real.exp (-r/t) := by
    rw [Real.exp_le_exp, neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left hr hn0 ht.1)
  simpa only [mul_assoc] using
    mul_le_mul hpow he (Real.exp_nonneg _) (by positivity)


open MeasureTheory Set Filter intervalIntegral in
theorem green_profile_tsum_le_integral {b r : ℝ} {k : ℕ}
    (hb : 1 < b) (hr : 0 ≤ r) (hk : 0 < k) :
    (∑' j : ℕ, (k+j : ℝ)^(-b) * Real.exp (-r/(k+j : ℝ))) ≤
      (2 : ℝ)^b * (∫ t in Ioi (k : ℝ), t^(-b) * Real.exp (-r/t)) := by
  let f (t : ℝ) := t^(-b) * Real.exp (-r/t)
  let u (j : ℕ) : ℝ := k+j
  let C := (2 : ℝ)^b
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hu (j : ℕ) : 1 ≤ u j := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t := by dsimp [f]; positivity
  have hf (t : ℝ) (ht : 0 ≤ t) : f t ≤ t^(-b) :=
    mul_le_of_le_one_right (Real.rpow_nonneg ht _)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) ht))
  have hi : IntegrableOn f (Ioi (k : ℝ)) := by
    apply (integrableOn_Ioi_rpow_of_lt (show -b < -1 by linarith)
      (show (0 : ℝ) < k by linarith)).mono' (Measurable.aestronglyMeasurable (by unfold f; fun_prop))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := by linarith [mem_Ioi.mp ht]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hp t ht0)] using hf t ht0
  have hsum : Summable (fun j => f (u j)) := by
    apply Summable.of_nonneg_of_le (fun j => hp _ (by linarith [hu j]))
      (fun j => hf _ (by linarith [hu j]))
    simpa only [u, Nat.cast_add, add_comm] using
      (summable_nat_add_iff k).mpr (Real.summable_nat_rpow.mpr (show -b < -1 by linarith))
  have hnext (j : ℕ) : u (j+1) = u j+1 := by simp [u, Nat.cast_add, add_assoc]
  have hui (j : ℕ) : IntervalIntegrable f volume (u j) (u (j+1)) := by
    rw [hnext]
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith : u j ≤ u j+1)]
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1, hu j]
    exact ((Real.contDiffAt_rpow_const_of_ne (n := 0) ht0.ne').mul
      ((contDiffAt_const.div contDiffAt_id ht0.ne').exp)).continuousAt.continuousWithinAt
  have hc (j : ℕ) : f (u j) ≤ C * (∫ t in u j..u (j+1), f t) := by
    rw [hnext, ← intervalIntegral.integral_const_mul]
    have hab : u j ≤ u j+1 := by linarith
    have hh := integral_mono_on hab (intervalIntegrable_const (c := f (u j)))
      (by simpa only [hnext] using (hui j).const_mul C)
      (fun t ht => green_profile_sample_le (by linarith) hr (hu j) ht)
    simpa using hh
  have hut : Tendsto u atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (a - k)
    filter_upwards [eventually_ge_atTop N] with j hj
    have hj' : (N : ℝ) ≤ j := by exact_mod_cast hj
    dsimp [u]
    linarith
  exact le_of_tendsto_of_tendsto hsum.hasSum.tendsto_sum_nat
    ((intervalIntegral_tendsto_integral_Ioi (k : ℝ) hi hut).const_mul C)
    (Eventually.of_forall fun N => by
      have h := sum_le_sum (s := range N) (fun j _ => hc j)
      rw [← mul_sum, sum_integral_adjacent_intervals (fun j _ => hui j), show u 0 = k by simp [u]] at h
      exact h)


open MeasureTheory Set in
theorem integrable_green_gaussian_profile {b r : ℝ} (hb : 1 < b) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t^(-b) * Real.exp (-r/t)) (Ioi 0) := by
  by_contra h
  have hi := integral_green_gaussian_profile hb hr
  rw [integral_undef h] at hi
  exact (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.Gamma_pos_of_pos (by linarith))).ne' hi.symm

open MeasureTheory Set in
theorem green_profile_tsum_le_gamma {b r : ℝ} {k : ℕ}
    (hb : 1 < b) (hr : 0 < r) (hk : 0 < k) :
    (∑' j : ℕ, (k+j : ℝ)^(-b) * Real.exp (-r/(k+j : ℝ))) ≤
      (2 : ℝ)^b * ((1/r)^(b-1) * Real.Gamma (b-1)) := by
  apply (green_profile_tsum_le_integral hb hr.le hk).trans
  rw [← integral_green_gaussian_profile hb hr]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply setIntegral_mono_set (integrable_green_gaussian_profile hb hr)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
  · exact Filter.Eventually.of_forall (Ioi_subset_Ioi (by positivity))

open MeasureTheory Set in
theorem green_profile_midpoint_tail_rate {b : ℝ} (hb : 1 < b) :
    ∃ C > 0, ∀ (r : ℝ), 0 < r → ∀ (k : ℕ), 0 < k → r ≤ (k : ℝ)^2 →
      |(∑' j : ℕ, (k+j : ℝ)^(-b) * Real.exp (-r/(k+j : ℝ))) -
        ∫ t in Ioi ((k : ℝ)-1/2), t^(-b) * Real.exp (-r/t)| ≤ C * (1/r)^(b+1) := by
  let D := Real.exp 1 * (2 : ℝ)^(b+4) * (b*(b+1)+(b+1)+1)
  let A := (2 : ℝ)^(b+2) * Real.Gamma (b+1)
  let B := (2 : ℝ)^(b+4) * Real.Gamma (b+3)
  have hD : 0 < D := by dsimp [D]; positivity
  have hA : 0 < A := mul_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith))
  have hB : 0 < B := mul_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith))
  refine ⟨D*(A+B)/24, by positivity, ?_⟩
  intro r hr k hk hkr
  let f (p : ℝ) (j : ℕ) := (k+j : ℝ)^(-p) * Real.exp (-r/(k+j : ℝ))
  have hsum (p : ℝ) (hp : 1 < p) : Summable (f p) := by
    have hm : Summable (fun j : ℕ => (k+j : ℝ)^(-p)) := by
      simpa only [Nat.cast_add, add_comm] using
        (summable_nat_add_iff k).mpr (Real.summable_nat_rpow.mpr (show -p < -1 by linarith))
    refine Summable.of_nonneg_of_le (fun j => by dsimp [f]; positivity) (fun j => ?_) hm
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
  have h₁ : (∑' j, f (b+2) j) ≤ A*(1/r)^(b+1) := by
    convert green_profile_tsum_le_gamma (b := b+2) (by linarith) hr hk using 1
    rw [show b+2-1 = b+1 by ring]
    dsimp [A]
    ring
  have h₂ : (∑' j, f (b+4) j) ≤ B*(1/r)^(b+3) := by
    convert green_profile_tsum_le_gamma (b := b+4) (by linarith) hr hk using 1
    rw [show b+4-1 = b+3 by ring]
    dsimp [B]
    ring
  have hpow : r^2 * (1/r)^(b+3) = (1/r)^(b+1) := by
    rw [show b+3 = (b+1)+2 by ring, Real.rpow_add (by positivity), Real.rpow_two]
    field_simp
  apply (green_profile_midpoint_tail hb hr.le hk hkr).trans
  have he (j : ℕ) :
      D * ((k+j : ℝ)^(-b-2) * (1+(r/(k+j : ℝ))^2) * Real.exp (-r/(k+j : ℝ))) / 24 =
        D/24 * (f (b+2) j + r^2*f (b+4) j) := by
    have ht : 0 < (k+j : ℝ) := by positivity
    dsimp [f]
    rw [show -(b+2) = -b-2 by ring, show -(b+4) = (-b-2)+(-2) by ring,
      Real.rpow_add ht, Real.rpow_neg ht.le, Real.rpow_two]
    field_simp
  change (∑' j : ℕ, D * ((k+j : ℝ)^(-b-2) * (1+(r/(k+j : ℝ))^2) *
    Real.exp (-r/(k+j : ℝ))) / 24) ≤ _
  simp_rw [he]
  rw [tsum_mul_left, (hsum (b+2) (by linarith)).tsum_add ((hsum (b+4) (by linarith)).mul_left _),
    tsum_mul_left]
  calc
    _ ≤ D/24 * (A*(1/r)^(b+1) + r^2*(B*(1/r)^(b+3))) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)))
        (by positivity)
    _ = _ := by rw [mul_comm B, ← mul_assoc, hpow]; ring


private theorem exp_neg_sqrt_div_four_le {r : ℝ} (hr : 0 < r) :
    Real.exp (-Real.sqrt r / 4) ≤ 6144 / r^2 := by
  have hq := Real.pow_div_factorial_le_exp (Real.sqrt r / 4) (by positivity) 4
  rw [show (Real.sqrt r/4)^4 = r^2 / 256 by
    calc
      _ = (Real.sqrt r ^ 2)^2 / 256 := by ring
      _ = _ := by rw [Real.sq_sqrt hr.le]] at hq
  have he : r^2 / 6144 ≤ Real.exp (Real.sqrt r / 4) := by norm_num at hq ⊢; linarith
  rw [neg_div, Real.exp_neg]
  simpa [one_div, div_eq_mul_inv, mul_comm] using
    (inv_anti₀ (by positivity : 0 < r^2 / 6144) he)

open MeasureTheory Set in
theorem green_profile_short_integral_rate {b r a : ℝ} (hb : 1 < b) (hr : 0 < r)
    (ha : a ≤ 2 * Real.sqrt r) :
    (∫ t in Ioc (0 : ℝ) a, t^(-b) * Real.exp (-r/t)) ≤
      (6144 * (2 : ℝ)^(b-1) * Real.Gamma (b-1)) * (1/r)^(b+1) := by
  let F (s t : ℝ) := t^(-b) * Real.exp (-s/t)
  have hfi := integrable_green_gaussian_profile hb (show 0 < r/2 by positivity)
  have hsub : Ioc (0 : ℝ) a ⊆ Ioi 0 := fun _ h => h.1
  have hcomp (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) a) : F r t ≤ (6144/r^2) * F (r/2) t := by
    have ht0 : 0 < t := ht.1
    have hs0 : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    have hlow : Real.sqrt r / 4 ≤ (r/2)/t := by
      apply (le_div_iff₀ ht0).mpr
      have h := mul_le_mul_of_nonneg_left (ht.2.trans ha)
        (show 0 ≤ Real.sqrt r / 4 by positivity)
      nlinarith only [h, Real.sq_sqrt hr.le]
    have he := (Real.exp_le_exp.mpr (neg_le_neg hlow)).trans (by simpa only [neg_div] using exp_neg_sqrt_div_four_le hr)
    calc
      _ = Real.exp (-(r/2)/t) * F (r/2) t := by
        dsimp [F]
        rw [show -r/t = -(r/2)/t + -(r/2)/t by ring, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa only [neg_div] using he)
        (by dsimp [F]; positivity)
  calc
    _ ≤ ∫ t in Ioc (0 : ℝ) a, (6144/r^2) * F (r/2) t :=
      setIntegral_mono_on ((integrable_green_gaussian_profile hb hr).mono_set hsub)
        (IntegrableOn.mono_set (hfi.const_mul _) hsub) measurableSet_Ioc hcomp
    _ ≤ (6144/r^2) * ∫ t in Ioi (0 : ℝ), F (r/2) t := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply setIntegral_mono_set hfi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
      · exact Filter.Eventually.of_forall hsub
    _ = _ := by
      dsimp [F]
      rw [integral_green_gaussian_profile hb (by positivity : 0 < r/2)]
      rw [show 1/(r/2) = 2*(1/r) by ring, Real.mul_rpow (by norm_num) (by positivity),
        show b+1 = (b-1)+2 by ring, Real.rpow_add (by positivity), Real.rpow_two]
      ring


open MeasureTheory Set intervalIntegral in
theorem green_profile_short_sum_rate {b r : ℝ} {k : ℕ}
    (hb : 1 < b) (hr : 0 < r) (hk : (k : ℝ) ≤ 2*Real.sqrt r) :
    (∑ j ∈ range (k-1), ((j : ℝ)+1)^(-b) * Real.exp (-r/((j : ℝ)+1))) ≤
      ((2 : ℝ)^b * (6144 * (2 : ℝ)^(b-1) * Real.Gamma (b-1))) * (1/r)^(b+1) := by
  by_cases hk0 : k = 0
  · subst k
    simp only [Nat.zero_sub, range_zero, sum_empty]
    have hg := Real.Gamma_pos_of_pos (show 0 < b-1 by linarith)
    positivity
  let f (t : ℝ) := t^(-b) * Real.exp (-r/t)
  let a (j : ℕ) : ℝ := j+1
  let C := (2 : ℝ)^b
  have ha (j : ℕ) : a (j+1) = a j+1 := by simp [a, Nat.cast_add, add_assoc]
  have hf (j : ℕ) : IntervalIntegrable f volume (a j) (a (j+1)) := by
    rw [ha, intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : a j ≤ a j+1)]
    apply (integrable_green_gaussian_profile hb hr).mono_set
    intro t ht
    exact lt_of_le_of_lt (by dsimp [a]; positivity) ht.1
  have hc (j : ℕ) : f (a j) ≤ C * (∫ t in a j..a (j+1), f t) := by
    rw [ha, ← intervalIntegral.integral_const_mul]
    have hab : a j ≤ a j+1 := by linarith
    have h := integral_mono_on hab (intervalIntegrable_const (c := f (a j)))
      (by simpa only [ha] using (hf j).const_mul C)
      (fun t ht => green_profile_sample_le (by linarith : 0 ≤ b) hr.le
        (by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) j]) ht)
    simpa using h
  have hsum := sum_le_sum (s := range (k-1)) (fun j _ => hc j)
  have hak : a (k-1) = k := by
    dsimp [a]
    exact_mod_cast Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)
  rw [← mul_sum, sum_integral_adjacent_intervals (fun j _ => hf j), hak] at hsum
  apply hsum.trans
  have h1k : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
  have ha0 : a 0 = 1 := by simp [a]
  rw [ha0, integral_of_le h1k]
  have hmono : (∫ t in Ioc (1 : ℝ) k, f t) ≤ ∫ t in Ioc (0 : ℝ) k, f t := by
    apply setIntegral_mono_set ((integrable_green_gaussian_profile hb hr).mono_set
      (show Ioc (0 : ℝ) (k : ℝ) ⊆ Ioi 0 from fun _ ht => ht.1))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le
    · exact Filter.Eventually.of_forall (Ioc_subset_Ioc_left zero_le_one)
  exact (mul_le_mul_of_nonneg_left (hmono.trans (green_profile_short_integral_rate hb hr hk))
    (by dsimp [C]; positivity)).trans_eq (by simp only [C, mul_assoc])


open MeasureTheory Set in
/-- The Gaussian-profile sum estimate of Lawler–Limic, Lemma 4.3.2. -/
theorem green_gaussian_sum_expansion {b : ℝ} (hb : 1 < b) :
    ∃ C > 0, ∀ r : ℝ, 1 ≤ r →
      |(∑' j : ℕ, ((j : ℝ)+1)^(-b) * Real.exp (-r/((j : ℝ)+1))) -
        (1/r)^(b-1) * Real.Gamma (b-1)| ≤ C * (1/r)^(b+1) := by
  obtain ⟨A, hA, htail⟩ := green_profile_midpoint_tail_rate hb
  let B := 6144 * (2 : ℝ)^(b-1) * Real.Gamma (b-1)
  have hB : 0 < B := mul_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith))
  refine ⟨A + (2 : ℝ)^b * B + B, by positivity, ?_⟩
  intro r hr
  have hr0 : 0 < r := by linarith
  let k := ⌈Real.sqrt r⌉₊
  have hs : 1 ≤ Real.sqrt r := by simpa using Real.sqrt_le_sqrt hr
  have hsk : Real.sqrt r ≤ (k : ℝ) := Nat.le_ceil _
  have hk : 0 < k := by
    by_contra! h
    have hk0 : k = 0 := by omega
    rw [hk0, Nat.cast_zero] at hsk
    linarith
  have hkr : r ≤ (k : ℝ)^2 := by
    nlinarith only [Real.sq_sqrt hr0.le, mul_nonneg (sub_nonneg.mpr hsk)
      (show 0 ≤ (k : ℝ) + Real.sqrt r by positivity)]
  have hk₂ : (k : ℝ) ≤ 2 * Real.sqrt r := by
    have h := Nat.ceil_lt_add_one (Real.sqrt_nonneg r)
    change (k : ℝ) < Real.sqrt r + 1 at h
    linarith
  let f (t : ℝ) := t^(-b) * Real.exp (-r/t)
  have hsum : Summable (fun j : ℕ => f ((j : ℝ)+1)) := by
    have hm : Summable (fun j : ℕ => ((j : ℝ)+1)^(-b)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (show -b < -1 by linarith))
    refine Summable.of_nonneg_of_le (fun j => by dsimp [f]; positivity) (fun j => ?_) hm
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
  let s := ∑ j ∈ range (k-1), f ((j : ℝ)+1)
  let S := ∑' j : ℕ, f ((k : ℝ)+j)
  let a := (k : ℝ)-1/2
  let i := ∫ t in Set.Ioc (0 : ℝ) a, f t
  let I := ∫ t in Set.Ioi a, f t
  have hsS : (∑' j : ℕ, f ((j : ℝ)+1)) = s+S := by
    rw [← hsum.sum_add_tsum_nat_add (k-1)]
    unfold s S
    congr 1
    apply tsum_congr
    intro j
    congr 1
    have h : j+(k-1)+1 = k+j := by omega
    exact_mod_cast h
  have hka : 0 ≤ a := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [a]
    linarith
  have hiI : (∫ t in Set.Ioi (0 : ℝ), f t) = i+I := by
    have hsubset : Set.Ioi a ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hka
    have he : Set.Ioi (0 : ℝ) \ Set.Ioi a = Set.Ioc 0 a := by
      ext t
      simp
    have hi' := MeasureTheory.setIntegral_sdiff measurableSet_Ioi
      (integrable_green_gaussian_profile hb hr0) hsubset
    rw [he] at hi'
    dsimp [i, I]
    linarith only [hi']
  have hs0 : 0 ≤ s := sum_nonneg fun _ _ => by dsimp [f]; positivity
  have hi0 : 0 ≤ i :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioc (fun t ht =>
      mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le)
  have hsmall := green_profile_short_sum_rate hb hr0 hk₂
  have hsmall' := green_profile_short_integral_rate hb hr0 (show a ≤ 2*Real.sqrt r by dsimp [a]; linarith)
  have hlarge := htail r hr0 k hk hkr
  change s ≤ ((2 : ℝ)^b*B)*(1/r)^(b+1) at hsmall
  change i ≤ B*(1/r)^(b+1) at hsmall'
  change |S-I| ≤ A*(1/r)^(b+1) at hlarge
  change |(∑' j : ℕ, f ((j : ℝ)+1)) - _| ≤ _
  rw [hsS, ← integral_green_gaussian_profile hb hr0, hiI,
    show s+S-(i+I) = (S-I)+(s-i) by ring]
  calc
    _ ≤ |S-I| + |s-i| := abs_add_le _ _
    _ ≤ A*(1/r)^(b+1) + ((2 : ℝ)^b*B)*(1/r)^(b+1) + B*(1/r)^(b+1) := by
      have hh := (abs_sub s i).trans_eq (by rw [abs_of_nonneg hs0, abs_of_nonneg hi0])
      linarith only [hh, hsmall, hsmall', hlarge]
    _ = _ := by ring


/-- The summed transition-kernel comparison in the lattice Green expansion.
The unweighted Gaussian profile is appropriate after summation over times,
including the bipartite correction in the transition-kernel estimate. -/
def LatticeGaussianComparison : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ (R : ℕ) (D : ℝ), 0 ≤ D ∧
    ∀ z : Lattice d, (R : ℝ) ≤ latticeDistance 0 z → z ≠ 0 →
      let s := latticeDistance 0 z
      let b := (d : ℝ)/2
      let p := ((d : ℝ)/(2*Real.pi))^b
      |latticeGreen 0 z - p * (∑' j : ℕ, ((j : ℝ)+1)^(-b) *
        Real.exp (-(b*s^2)/((j : ℝ)+1)))| ≤ D / s^d

private theorem green_expansion_of_scaled_gaussian_comparison
    (h : ∀ d : ℕ, 3 ≤ d → ∃ (R : ℕ) (D a p : ℝ), 0 ≤ D ∧ 1 ≤ a ∧ 0 < p ∧
      ∀ z : Lattice d, (R : ℝ) ≤ latticeDistance 0 z → z ≠ 0 →
        let s := latticeDistance 0 z
        |latticeGreen 0 z - p * (∑' j : ℕ, ((j : ℝ)+1)^(-(d : ℝ)/2) *
          Real.exp (-(a*s^2)/((j : ℝ)+1)))| ≤ D / s^d) :
    ∀ d : ℕ, 3 ≤ d → ∃ (R : ℕ) (A B : ℝ), 0 < A ∧ 0 ≤ B ∧
      ∀ z : Lattice d, (R : ℝ) ≤ latticeDistance 0 z → z ≠ 0 →
        |latticeGreen 0 z - A / latticeDistance 0 z ^ (d-2)| ≤
          B / latticeDistance 0 z ^ d := by
  intro d hd
  obtain ⟨R, D, a, p, hD, ha, hp, hcmp⟩ := h d hd
  let b := (d : ℝ)/2
  have hb : 1 < b := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [b]
    linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨C, hC, hg⟩ := green_gaussian_sum_expansion hb
  let A := p * ((1/a)^(b-1) * Real.Gamma (b-1))
  let E := p*C*(1/a)^(b+1)
  have hA : 0 < A := mul_pos hp (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith)))
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨max R 1, A, D+E, hA, by positivity, ?_⟩
  intro z hz hz0
  let s := latticeDistance 0 z
  have hR : (R : ℝ) ≤ s := (Nat.cast_le.mpr (le_max_left _ _)).trans hz
  have hs : 1 ≤ s := by
    simpa only [Nat.cast_one] using (Nat.cast_le.mpr (le_max_right R 1)).trans hz
  have hs0 : 0 < s := by linarith
  have hrs : 1 ≤ a*s^2 := by nlinarith only [mul_le_mul_of_nonneg_left (show 1 ≤ s^2 by nlinarith) ha0.le, ha]
  let g := ∑' j : ℕ, ((j : ℝ)+1)^(-b) * Real.exp (-(a*s^2)/((j : ℝ)+1))
  have hscale (c : ℝ) :
      (1/(a*s^2))^c = (1/a)^c * (s^(2*c))⁻¹ := by
    rw [show 1/(a*s^2) = (1/a)*(1/s^2) by field_simp, Real.mul_rpow (by positivity) (by positivity), one_div (s^2),
      Real.inv_rpow (by positivity), ← Real.rpow_two, ← Real.rpow_mul hs0.le]
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hmain : p * ((1/(a*s^2))^(b-1) * Real.Gamma (b-1)) = A / s^(d-2) := by
    rw [hscale, show 2*(b-1) = ((d-2 : ℕ) : ℝ) by
      dsimp [b]
      rw [Nat.cast_sub (show 2 ≤ d by omega)]
      push_cast
      ring, Real.rpow_natCast]
    dsimp [A]
    rw [div_eq_mul_inv]
    ring
  have herr : p*(C*(1/(a*s^2))^(b+1)) ≤ E / s^d := by
    rw [hscale, show 2*(b+1) = (d : ℝ)+2 by dsimp [b]; ring]
    have hh : (s^((d : ℝ)+2))⁻¹ ≤ (s^d)⁻¹ := by
      apply inv_anti₀ (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hs (by linarith)
    calc
      _ = E * (s^((d : ℝ)+2))⁻¹ := by dsimp [E]; ring
      _ ≤ _ := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hh hE.le
  have h₁ : |latticeGreen 0 z - p*g| ≤ D/s^d := by
    have hh := hcmp z hR hz0
    dsimp [g, b]
    simpa only [neg_div] using hh
  have h₂ : |p*g - A/s^(d-2)| ≤ E/s^d := by
    rw [← hmain, ← mul_sub, abs_mul, abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left (hg (a*s^2) hrs) hp.le).trans herr
  calc
    _ = |(latticeGreen 0 z - p*g) + (p*g - A/s^(d-2))| := by
      change |latticeGreen 0 z - A/s^(d-2)| = _
      congr 1
      ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ (D+E)/s^d := by rw [add_div]; exact add_le_add h₁ h₂

theorem lemma_2_4_of_lattice_gaussian_comparison (h : LatticeGaussianComparison) : Lemma24 := by
  apply lemma_2_4_of_green_expansion
  apply green_expansion_of_scaled_gaussian_comparison
  intro d hd
  obtain ⟨R, D, hD, hcmp⟩ := h d hd
  let b := (d : ℝ)/2
  have hb : 1 ≤ b := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [b]
    linarith
  refine ⟨R, D, b, ((d : ℝ)/(2*Real.pi))^b, hD, hb, by positivity, ?_⟩
  intro z hz hz0
  simpa only [b, neg_div] using hcmp z hz hz0

/-- The form of the summed local central limit estimate for the aperiodic
walk, with covariance `(1-e)/d` times the identity. -/
def LazyLatticeGaussianComparison (e : ℝ) : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ (R : ℕ) (D : ℝ), 0 ≤ D ∧
    ∀ z : Lattice d, (R : ℝ) ≤ latticeDistance 0 z → z ≠ 0 →
      let s := latticeDistance 0 z
      let b := (d : ℝ)/2
      let a := b/(1-e)
      let p := ((d : ℝ)/(2*Real.pi*(1-e)))^b
      |lazyLatticeGreen e 0 z - p * (∑' j : ℕ, ((j : ℝ)+1)^(-b) *
        Real.exp (-(a*s^2)/((j : ℝ)+1)))| ≤ D / s^d

theorem green_expansion_of_lazy_lattice_gaussian_comparison {e : ℝ} (he : 0 ≤ e) (he' : e < 1)
    (h : LazyLatticeGaussianComparison e) :
    ∀ d : ℕ, 3 ≤ d → ∃ (R : ℕ) (A B : ℝ), 0 < A ∧ 0 ≤ B ∧
      ∀ z : Lattice d, (R : ℝ) ≤ latticeDistance 0 z → z ≠ 0 →
        |latticeGreen 0 z - A / latticeDistance 0 z ^ (d-2)| ≤
          B / latticeDistance 0 z ^ d := by
  apply green_expansion_of_scaled_gaussian_comparison
  intro d hd
  obtain ⟨R, D, hD, hcmp⟩ := h d hd
  let b := (d : ℝ)/2
  let a := b/(1-e)
  let p := ((d : ℝ)/(2*Real.pi*(1-e)))^b
  have hden : 0 < 1-e := sub_pos.mpr he'
  have ha : 1 ≤ a := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [a, b]
    apply (le_div_iff₀ hden).mpr
    linarith
  refine ⟨R, (1-e)*D, a, (1-e)*p, by positivity, ha, by dsimp [p]; positivity, ?_⟩
  intro z hz hz0
  let s := latticeDistance 0 z
  let g := ∑' j : ℕ, ((j : ℝ)+1)^(-(d : ℝ)/2) * Real.exp (-(a*s^2)/((j : ℝ)+1))
  have hh : |lazyLatticeGreen e 0 z - p*g| ≤ D / s^d := by
    dsimp [p, g, a, b, s]
    simpa only [neg_div] using hcmp z hz hz0
  change |latticeGreen 0 z - ((1-e)*p)*g| ≤ ((1-e)*D) / s^d
  rw [mul_div_assoc, mul_assoc]
  have heq : latticeGreen 0 z = (1-e)*lazyLatticeGreen e 0 z := by
    rw [lazyLatticeGreen_eq he he' hd]
    field_simp
  rw [heq, ← mul_sub, abs_mul, abs_of_pos hden]
  exact mul_le_mul_of_nonneg_left hh hden.le


/-- The integral test for the power-law remainder, with a positive
integer cutoff. -/
theorem tsum_power_tail_le {b : ℝ} (hb : 0 < b) {m : ℕ} (hm : 0 < m) :
    (∑' j : ℕ, ((j : ℝ)+m+1)^(-b-1)) ≤ (m : ℝ)^(-b)/b := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hp : -b-1 < -1 := by linarith
  have hanti : AntitoneOn (fun t : ℝ => t^(-b-1)) (Set.Ici (m : ℝ)) :=
    fun _ hu _ _ huv => Real.rpow_le_rpow_of_nonpos (hm'.trans_le hu) huv (by linarith)
  have h := hanti.tsum_comp_add_le_integral m (integrableOn_Ioi_rpow_of_lt hp hm')
    (fun t ht => Real.rpow_nonneg ((le_of_lt hm').trans (le_of_lt ht)) _)
  rw [integral_Ioi_rpow_of_lt hp hm', show -b-1+1 = -b by ring, neg_div_neg_eq] at h
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- Summing the Gaussian factor in the intermediate-time local central limit
error gives the required inverse power of the displacement. -/
theorem green_intermediate_gaussian_tsum_le {d : ℕ} {c s : ℝ}
    (hd : 0 < d) (hc : 0 < c) (hs : 0 < s) {m : ℕ} (hm : 0 < m) :
    let k := d+3
    let b := ((d : ℝ)+2+k)/2
    (∑' j : ℕ, s^k * (m+j : ℝ)^(-b) * Real.exp (-(c*s^2)/(m+j : ℝ))) ≤
      ((2 : ℝ)^b * (1/c)^(b-1) * Real.Gamma (b-1)) / s^d := by
  dsimp only
  let k := d+3
  let b := ((d : ℝ)+2+k)/2
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : 1 < b := by dsimp [b, k]; push_cast; linarith
  have hr : 0 < c*s^2 := by positivity
  have hg := green_profile_tsum_le_gamma (b := b) hb hr hm
  calc
    _ = s^k * (∑' j : ℕ, (m+j : ℝ)^(-b) * Real.exp (-(c*s^2)/(m+j : ℝ))) := by
      simp only [mul_assoc, tsum_mul_left, k, b]
    _ ≤ s^k * ((2 : ℝ)^b * ((1/(c*s^2))^(b-1) * Real.Gamma (b-1))) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by
      have hpow : ((1/(c*s^2))^(b-1)) = (1/c)^(b-1) * (s^(2*(b-1)))⁻¹ := by
        rw [show 1/(c*s^2) = (1/c)*(1/s^2) by field_simp, Real.mul_rpow (by positivity)
          (by positivity), one_div (s^2), Real.inv_rpow (by positivity), ← Real.rpow_two,
          ← Real.rpow_mul hs.le]
      have hexp : 2*(b-1) = ((d+k : ℕ) : ℝ) := by dsimp [b]; push_cast; ring
      change s^k * _ = ((2 : ℝ)^b * (1/c)^(b-1) * Real.Gamma (b-1)) / s^d
      rw [hpow, hexp, Real.rpow_natCast, pow_add]
      field_simp
      ring

/-- Summing both terms of the intermediate-time error in (4.14).
The cutoff `m+1` is used with `m` comparable to the displacement. -/
theorem green_intermediate_error_tsum_le {d : ℕ} {c s : ℝ}
    (hd : 0 < d) (hc : 0 < c) (hs : 0 < s) {m : ℕ} (hm : 0 < m)
    (hcut : s/2 ≤ (m : ℝ)) :
    let k := d+3
    let b := ((d : ℝ)+2+k)/2
    (∑' j : ℕ, (s^k * (m+j+1 : ℝ)^(-b) * Real.exp (-(c*s^2)/(m+j+1 : ℝ)) +
      (m+j+1 : ℝ)^(-(d : ℝ)-1))) ≤
      (((2 : ℝ)^b * (1/c)^(b-1) * Real.Gamma (b-1)) + (2 : ℝ)^d/d) / s^d := by
  dsimp only
  let k := d+3
  let b := ((d : ℝ)+2+k)/2
  have hb : 1 < b := by dsimp [b, k]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) d]
  let v (j : ℕ) := (m+j+1 : ℝ)
  let f (j : ℕ) := s^k * (v j)^(-b) * Real.exp (-(c*s^2)/v j)
  let g (j : ℕ) := (v j)^(-(d : ℝ)-1)
  have hv (j : ℕ) : 0 < v j := by dsimp [v]; positivity
  have hsum (p : ℝ) (hp : p < -1) : Summable (fun j : ℕ => (v j)^p) := by
    simpa only [v, Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] using
      (summable_nat_add_iff (m+1)).mpr (Real.summable_nat_rpow.mpr hp)
  have hf : Summable f := by
    apply Summable.of_nonneg_of_le (fun j => by dsimp [f]; positivity) _
      ((hsum (-b) (by linarith)).mul_left (s^k))
    intro j
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (hv j).le))
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hg : Summable g := hsum _ (by linarith)
  change (tsum (fun j : ℕ => f j + g j)) ≤
    (((2 : ℝ)^b * (1/c)^(b-1) * Real.Gamma (b-1)) + (2 : ℝ)^d/d) / s^d
  rw [hf.tsum_add hg, add_div]
  apply add_le_add
  · simpa only [f, v, k, b, Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
      green_intermediate_gaussian_tsum_le hd hc hs (m := m+1) (by omega)
  ·
    have hh : (∑' j, g j) ≤ (m : ℝ)^(-(d : ℝ))/(d : ℝ) := by
      simpa only [g, v, add_comm (m : ℝ)] using tsum_power_tail_le hd' hm
    apply hh.trans
    have hpow := Real.rpow_le_rpow_of_nonpos (show 0 < s/2 by positivity) hcut (show -(d : ℝ) ≤ 0 by linarith)
    have hpow' : (s/2)^(-(d : ℝ)) = (2 : ℝ)^d/s^d := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div]
    rw [hpow'] at hpow
    exact (div_le_div_of_nonneg_right hpow hd'.le).trans_eq (by ring)

theorem lemma_2_4_of_lazy_lattice_gaussian_comparison {e : ℝ} (he : 0 ≤ e) (he' : e < 1)
    (h : LazyLatticeGaussianComparison e) : Lemma24 :=
  lemma_2_4_of_green_expansion (green_expansion_of_lazy_lattice_gaussian_comparison he he' h)

end ZeroAverageGFF
