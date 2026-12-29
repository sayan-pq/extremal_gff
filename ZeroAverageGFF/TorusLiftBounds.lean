module
public import ZeroAverageGFF.TorusPeriodization
public import ZeroAverageGFF.LatticeGreenExpansion
public import ZeroAverageGFF.TorusShortTime

/-! # Counting and estimating the lattice lifts in the torus Green sum -/

@[expose] public section
noncomputable section
open Finset

namespace ZeroAverageGFF
variable {d : ℕ} {n : ℕ+}

/-- A lattice point in the projection fiber over `y`. -/
def translatedLift (y : Torus d n) (v : Lattice d) : Lattice d :=
  fun i => liftSite y i + (n : ℕ)*(v i)

@[simp] theorem projectSite_translatedLift (y : Torus d n) (v : Lattice d) :
    projectSite (translatedLift y v) = y := (projectSiteFiberEquiv y v).property

private theorem cyclicDistance_le_abs (a : ℤ) :
    ((min ((a : ZMod n).val) ((-a : ℤ) : ZMod n).val : ℕ) : ℤ) ≤ |a| := by
  have hpos (b : ℤ) (hb : 0 ≤ b) : (((b : ZMod n).val : ℕ) : ℤ) ≤ b := by
    rw [← Int.toNat_of_nonneg hb, Int.cast_natCast, ZMod.val_natCast]
    exact_mod_cast Nat.mod_le b.toNat (n : ℕ)
  rcases le_total 0 a with hi | hi
  · rw [abs_of_nonneg hi]
    exact (Int.ofNat_le.mpr (min_le_left _ _)).trans (hpos a hi)
  · rw [abs_of_nonpos hi]
    exact (Int.ofNat_le.mpr (min_le_right _ _)).trans (hpos (-a) (neg_nonneg.mpr hi))

private theorem coordinate_abs_le_latticeDistance (x y : Lattice d) (i : Fin d) :
    |(x i : ℝ)-(y i : ℝ)| ≤ latticeDistance x y := by
  unfold latticeDistance
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (f := fun j => ((x j : ℝ)-(y j : ℝ))^2)
    (fun _ _ => sq_nonneg _) (mem_univ i))

/-- The Euclidean distance of every lift controls the graph distance on
the torus, with a dimension-dependent factor. -/
theorem torusDistance_le_latticeDistance (x y : Lattice d) :
    torusDistance (projectSite x : Torus d n) (projectSite y) ≤ d*latticeDistance x y := by
  unfold torusDistance
  calc
    _ ≤ ∑ i : Fin d, latticeDistance x y := by
      apply sum_le_sum
      intro i _
      have h := cyclicDistance_le_abs (n := n) (x i-y i)
      have hh : ((min ((↑(x i-y i) : ZMod n).val)
            ((↑(-(x i-y i)) : ZMod n).val) : ℕ) : ℝ) ≤
          |((x i-y i : ℤ) : ℝ)| := by exact_mod_cast h
      exact (by simpa only [projectSite, Int.cast_sub, Int.cast_neg, neg_sub] using hh :
        _ ≤ |(x i : ℝ)-(y i : ℝ)|).trans (coordinate_abs_le_latticeDistance x y i)
    _ = _ := by simp

theorem torusDistance_le_translatedLift (x y : Torus d n) (v : Lattice d) :
    torusDistance x y ≤ d*latticeDistance (liftSite x) (translatedLift y v) := by
  simpa only [projectSite_liftSite, projectSite_translatedLift] using
    torusDistance_le_latticeDistance (n := n) (liftSite x) (translatedLift y v)

/-- A box of indices containing every lift that is within the specified
coordinate distance of the starting site. -/
def liftIndexBox (d : ℕ) (n : ℕ+) (R : ℝ) : Finset (Lattice d) :=
  Fintype.piFinset fun _ : Fin d =>
    let M : ℤ := (⌈R/((n : ℕ) : ℝ)⌉₊ : ℕ)+1
    Icc (-M) M

theorem mem_liftIndexBox_of_coord (x y : Torus d n) (v : Lattice d) {R : ℝ}
    (h : ∀ i, |(liftSite x i : ℝ)-(translatedLift y v i : ℝ)| ≤ R) :
    v ∈ liftIndexBox d n R := by
  apply Fintype.mem_piFinset.mpr
  intro i
  let N : ℝ := (n : ℕ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast n.pos
  have hxl : 0 ≤ (liftSite x i : ℝ) := by unfold liftSite; positivity
  have hyl : 0 ≤ (liftSite y i : ℝ) := by unfold liftSite; positivity
  have hxu : (liftSite x i : ℝ) < N := by
    unfold liftSite N
    exact_mod_cast ZMod.val_lt (x i)
  have hyu : (liftSite y i : ℝ) < N := by
    unfold liftSite N
    exact_mod_cast ZMod.val_lt (y i)
  have hab : |(liftSite x i : ℝ)-(liftSite y i : ℝ)| ≤ N := abs_le.mpr ⟨by linarith, by linarith⟩
  have he : (translatedLift y v i : ℝ) = (liftSite y i : ℝ)+N*(v i : ℝ) := by
    unfold translatedLift N
    push_cast
    rfl
  have hv : |(v i : ℝ)| ≤ R/N+1 := by
    have hdiff := h i
    rw [he, sub_add_eq_sub_sub] at hdiff
    have heq : (liftSite x i : ℝ)-(liftSite y i : ℝ) -
        ((liftSite x i : ℝ)-(liftSite y i : ℝ)-N*(v i : ℝ)) = N*(v i : ℝ) := by ring
    have hh := abs_sub ((liftSite x i : ℝ)-(liftSite y i : ℝ))
      ((liftSite x i : ℝ)-(liftSite y i : ℝ)-N*(v i : ℝ))
    rw [heq, abs_mul, abs_of_pos hN] at hh
    have hq : N*|(v i : ℝ)| ≤ R+N := hh.trans (by linarith)
    have hq' := (le_div_iff₀ hN).mpr (by simpa only [mul_comm] using hq)
    simpa only [add_div, div_self hN.ne'] using hq'
  have hc : |(v i : ℝ)| ≤ (⌈R/N⌉₊ : ℝ)+1 := hv.trans (by linarith [Nat.le_ceil (R/N)])
  obtain ⟨hl, hu⟩ := abs_le.mp hc
  change v i ∈ Icc (-((⌈R/N⌉₊ : ℤ)+1)) ((⌈R/N⌉₊ : ℤ)+1)
  exact mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

theorem mem_liftIndexBox_of_distance (x y : Torus d n) (v : Lattice d) {R : ℝ}
    (h : latticeDistance (liftSite x) (translatedLift y v) ≤ R) :
    v ∈ liftIndexBox d n R :=
  mem_liftIndexBox_of_coord x y v fun i => (coordinate_abs_le_latticeDistance _ _ i).trans h

theorem card_liftIndexBox_le {R : ℝ} (hR : 0 ≤ R) :
    ((liftIndexBox d n R).card : ℝ) ≤ (2*R/((n : ℕ) : ℝ)+5)^d := by
  let N : ℝ := (n : ℕ)
  let M := ⌈R/N⌉₊
  have hN : 0 < N := by dsimp [N]; exact_mod_cast n.pos
  have hM : (M : ℝ) < R/N+1 := Nat.ceil_lt_add_one (div_nonneg hR hN.le)
  have hc : (Icc (-((M : ℤ)+1)) ((M : ℤ)+1)).card = 2*M+3 := by
    rw [Int.card_Icc]
    omega
  have he : (liftIndexBox d n R).card = (2*M+3)^d := by
    unfold liftIndexBox
    rw [Fintype.card_piFinset]
    change (∏ _ : Fin d, (Icc (-((M : ℤ)+1)) ((M : ℤ)+1)).card) = _
    simp only [hc, prod_const, card_univ, Fintype.card_fin]
  rw [he, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (by push_cast; change 2*(M : ℝ)+3 ≤ 2*R/N+5; linarith only [hM, show 2*R/N = 2*(R/N) by ring]) _


theorem torusDistance_pos {x y : Torus d n} (hxy : x ≠ y) : 0 < torusDistance x y := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (funext h)
  have hp : 0 < (x i-y i).val := Nat.pos_of_ne_zero
    (fun h => hi (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h)))
  have hq : 0 < (y i-x i).val := Nat.pos_of_ne_zero
    (fun h => hi ((sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h)).symm))
  unfold torusDistance
  exact sum_pos' (fun _ _ => Nat.cast_nonneg _) ⟨i, mem_univ _, by exact_mod_cast lt_min hp hq⟩

private theorem zero_partial_sum_outside_liftIndexBox (K : ℕ)
    (x y : Torus d n) (v : Lattice d) (hv : v ∉ liftIndexBox d n K) :
    ∑ k ∈ range K, transition k (liftSite x) (translatedLift y v) = 0 := by
  have hi : ∃ i, (K : ℝ) < |(liftSite x i : ℝ)-(translatedLift y v i : ℝ)| := by
    by_contra! h
    exact hv (mem_liftIndexBox_of_coord x y v h)
  obtain ⟨i, hi⟩ := hi
  have hi' : (K : ℤ) < |liftSite x i - translatedLift y v i| := by exact_mod_cast hi
  exact sum_eq_zero fun k hk => lattice_transition_eq_zero_of_coord k _ _ i
    (lt_trans (by exact_mod_cast mem_range.mp hk) hi')

/-- The contribution from near lifts is bounded by lattice Green decay.
The other lifts are bounded by the finite-time concentration estimate. -/
theorem torus_partial_sum_near_far (hd : 3 ≤ d) :
    ∃ C > 0, ∀ (n : ℕ+) (x y : Torus d n), x ≠ y → ∀ (K : ℕ), 0 < K → ∀ (R : ℝ), 0 < R →
      (∑ k ∈ range K, transition k x y) ≤
        (2*R/((n : ℕ) : ℝ)+5)^d * (C/torusDistance x y^(d-2)) +
        (2*(K : ℝ)/((n : ℕ) : ℝ)+5)^d * ((K : ℝ)*Real.exp (-R^2/(2*d*(K : ℝ)))) := by
  obtain ⟨c, C₀, hc, hcC, hgreen⟩ := lemma_2_4 d hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hC₀ : 0 < C₀ := hc.trans_le hcC
  refine ⟨C₀ * (d : ℝ)^(d-2), by positivity, ?_⟩
  intro n x y hxy K hK R hR
  classical
  let B := liftIndexBox d n K
  let N := B.filter fun v => latticeDistance (liftSite x) (translatedLift y v) ≤ R
  let F := B.filter fun v => R < latticeDistance (liftSite x) (translatedLift y v)
  let f (v : Lattice d) := ∑ k ∈ range K, transition k (liftSite x) (translatedLift y v)
  let D := torusDistance x y
  have hD : 0 < D := torusDistance_pos hxy
  have hN (v : Lattice d) (hv : v ∈ N) : f v ≤ (C₀*(d : ℝ)^(d-2))/D^(d-2) := by
    have hz : liftSite x ≠ translatedLift y v := by
      intro he
      exact hxy (by simpa using congrArg (projectSite (d := d) (n := n)) he)
    have h := (hgreen _ _ hz).2
    apply ((summable_transition hd (liftSite x) (translatedLift y v)).sum_le_tsum _
      (fun _ _ => transition_nonneg _ _ _)).trans
    apply h.trans
    let s := latticeDistance (liftSite x) (translatedLift y v)
    have hs : 0 < s := latticeDistance_pos hz
    have hDs : D/(d : ℝ) ≤ s := (div_le_iff₀ hd').mpr
      (by simpa only [mul_comm] using torusDistance_le_translatedLift x y v)
    have hp : (D/(d : ℝ))^(d-2) ≤ s^(d-2) :=
      pow_le_pow_left₀ (by positivity) hDs _
    change C₀/s^(d-2) ≤ _
    apply (div_le_div_of_nonneg_left hC₀.le (by positivity) hp).trans_eq
    rw [div_pow, div_div_eq_mul_div]
  have hF (v : Lattice d) (hv : v ∈ F) :
      f v ≤ (K : ℝ)*Real.exp (-R^2/(2*d*(K : ℝ))) := by
    have hl : R < latticeDistance (liftSite x) (translatedLift y v) := (mem_filter.mp hv).2
    calc
      _ ≤ ∑ k ∈ range K, Real.exp (-R^2/(2*d*(K : ℝ))) := sum_le_sum fun k hk =>
        lattice_transition_far_before_cutoff (by omega) hK hR _ _ hl.le (mem_range.mp hk).le
      _ = _ := by simp
  have hNcard : (N.card : ℝ) ≤ (2*R/((n : ℕ) : ℝ)+5)^d := by
    apply le_trans _ (card_liftIndexBox_le (n := n) (d := d) hR.le)
    exact_mod_cast card_le_card (fun v hv =>
      mem_liftIndexBox_of_distance x y v (mem_filter.mp hv).2)
  have hFcard : (F.card : ℝ) ≤ (2*(K : ℝ)/((n : ℕ) : ℝ)+5)^d :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
      (card_liftIndexBox_le (n := n) (d := d) (by positivity))
  rw [torus_transition_partial_sum_eq_sum_lifts]
  change (∑' v : Lattice d, f v) ≤ _
  rw [tsum_eq_sum (s := B) (fun v hv => zero_partial_sum_outside_liftIndexBox K x y v hv),
    ← sum_filter_add_sum_filter_not B (fun v => latticeDistance (liftSite x) (translatedLift y v) ≤ R) f]
  have hpart : (∑ v ∈ B.filter (fun v => ¬ latticeDistance (liftSite x) (translatedLift y v) ≤ R), f v) =
      ∑ v ∈ F, f v := by simp [F, not_le]
  rw [hpart]
  apply add_le_add
  · calc
      (∑ v ∈ N, f v) ≤ ∑ _ ∈ N, (C₀*(d : ℝ)^(d-2))/D^(d-2) := sum_le_sum hN
      _ = (N.card : ℝ) * ((C₀*(d : ℝ)^(d-2))/D^(d-2)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hNcard (by positivity)
  · calc
      _ ≤ ∑ _ ∈ F, (K : ℝ)*Real.exp (-R^2/(2*d*(K : ℝ))) := sum_le_sum hF
      _ = (F.card : ℝ)*((K : ℝ)*Real.exp (-R^2/(2*d*(K : ℝ)))) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hFcard (by positivity)


theorem torusDistance_le_side_mul_dimension (x y : Torus d n) :
    torusDistance x y ≤ (d : ℝ)*(n : ℕ) := by
  unfold torusDistance
  calc
    _ ≤ ∑ _ : Fin d, ((n : ℕ) : ℝ) := by
      apply sum_le_sum
      intro i _
      exact_mod_cast (min_le_left (x i-y i).val (y i-x i).val).trans (ZMod.val_lt (x i-y i)).le
    _ = _ := by simp

theorem torusGreen_near_far (hd : 3 ≤ d) :
    ∃ C > 0, ∀ (n : ℕ+) (x y : Torus d n), x ≠ y → ∀ (K : ℕ), 0 < K → ∀ (R : ℝ), 0 < R →
      let V := ((n : ℕ) : ℝ)^d
      let gap : ℝ := 8/(d*((n : ℕ) : ℝ)^2)
      let T := Real.log V/gap
      Real.exp 1*T ≤ K →
      |torusGreen x y| ≤
        (2*R/((n : ℕ) : ℝ)+5)^d * (C/torusDistance x y^(d-2)) +
        (2*(K : ℝ)/((n : ℕ) : ℝ)+5)^d * ((K : ℝ)*Real.exp (-R^2/(2*d*(K : ℝ)))) +
        T*Real.exp (-T) + T/V + 1/(gap*V) := by
  obtain ⟨C, hC, hsum⟩ := torus_partial_sum_near_far hd
  refine ⟨C, hC, ?_⟩
  intro n x y hxy K hK R hR V gap T hcut
  exact (torusGreen_le_truncated_occupation hd x y K hcut).trans
    (add_le_add_left (add_le_add_left (add_le_add_left
      (hsum n x y hxy K hK R hR) _) _) _)

end ZeroAverageGFF
