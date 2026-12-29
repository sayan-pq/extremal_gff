module
public import ZeroAverageGFF.ExitDecay

/-! # Counting nearby boundary pairs in the variance estimate -/

@[expose] public section
noncomputable section
open Finset Set

namespace ZeroAverageGFF
variable {d : ℕ} {n : ℕ+}

/-- Fixing one coordinate leaves at most d − 1 free coordinates on each
of the 2d faces. The coordinate ranges may depend on the center. -/
theorem card_le_of_coordinate_faces {A : Type} [DecidableEq A]
    (B : Finset (Fin d → A)) (D : Fin d → Finset A) (a b : A) (m : ℕ)
    (hD : ∀ i, (D i).card ≤ m) (hcoord : ∀ x ∈ B, ∀ i, x i ∈ D i)
    (hface : ∀ x ∈ B, ∃ i, x i = a ∨ x i = b) :
    B.card ≤ 2*d*m^(d-1) := by
  let F (p : Fin d × Bool) :=
    Fintype.piFinset (Function.update D p.1 {if p.2 then a else b})
  have hF (p : Fin d × Bool) : (F p).card ≤ m^(d-1) := by
    simp only [F, Fintype.card_piFinset]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ p.1)]
    simp only [Function.update_self, Finset.card_singleton, mul_one]
    calc
      _ ≤ ∏ _j ∈ (Finset.univ : Finset (Fin d)).erase p.1, m := by
        apply Finset.prod_le_prod
        intro j hj
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        exact hD j
      _ = _ := by simp
  have hsubset : B ⊆ Finset.univ.biUnion F := by
    intro x hx
    obtain ⟨i, hi⟩ := hface x hx
    have hh (v : Bool) (hv : x i = if v then a else b) :
        x ∈ F (i,v) := by
      simp only [F, Fintype.mem_piFinset]
      intro j
      by_cases hj : j = i
      · subst j
        simp [hv]
      · simpa [Function.update_of_ne hj] using hcoord x hx j
    apply Finset.mem_biUnion.mpr
    rcases hi with hi | hi
    · exact ⟨(i,true), mem_univ _, hh true hi⟩
    · exact ⟨(i,false), mem_univ _, hh false hi⟩
  calc
    _ ≤ _ := Finset.card_le_card hsubset
    _ ≤ ∑ p : Fin d × Bool, (F p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p : Fin d × Bool, m^(d-1) := Finset.sum_le_sum fun p _ => hF p
    _ = _ := by simp [mul_comm d 2]

theorem lattice_boundary_card (B : Finset (Lattice d))
    (hB : ∀ x ∈ B, x ∈ exteriorBoundary (latticeInnerBox d n)) :
    B.card ≤ 2*d*(n : ℕ)^(d-1) := by
  apply card_le_of_coordinate_faces B (fun _ => Finset.Icc (0 : ℤ) (((n : ℕ) : ℤ)-1))
    0 (((n : ℕ) : ℤ)-1) (n : ℕ)
  · intro i
    simp [Int.card_Icc]
  · intro x hx i
    exact Finset.mem_Icc.mpr ((lattice_inner_boundary_coordinate (hB x hx)).1 i)
  · exact fun x hx => (lattice_inner_boundary_coordinate (hB x hx)).2

theorem lattice_boundary_ball_card (B : Finset (Lattice d)) (x : Lattice d) (k : ℕ)
    (hB : ∀ y ∈ B, y ∈ exteriorBoundary (latticeInnerBox d n))
    (hball : ∀ y ∈ B, latticeDistance x y ≤ k) :
    B.card ≤ 2*d*(2*k+1)^(d-1) := by
  apply card_le_of_coordinate_faces B
    (fun i => Finset.Icc (x i - (k : ℤ)) (x i + (k : ℤ))) 0 (((n : ℕ) : ℤ)-1) (2*k+1)
  · intro i
    rw [Int.card_Icc]
    omega
  · intro y hy i
    have hh : |(x i : ℝ)-(y i : ℝ)| ≤ latticeDistance x y := by
      unfold latticeDistance
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => ((x j : ℝ)-(y j : ℝ))^2)
        (fun _ _ => sq_nonneg _) (mem_univ i))
    have hxy := abs_le.mp (hh.trans (hball y hy))
    apply Finset.mem_Icc.mpr
    exact ⟨by exact_mod_cast (show (x i : ℝ) - (k : ℝ) ≤ (y i : ℝ) by linarith [hxy.2]),
      by exact_mod_cast (show (y i : ℝ) ≤ (x i : ℝ) + (k : ℝ) by linarith [hxy.1])⟩
  · exact fun y hy => (lattice_inner_boundary_coordinate (hB y hy)).2

theorem torus_boundary_card (B : Finset (Torus d n))
    (hB : ∀ x ∈ B, x ∈ exteriorBoundary (torusInnerBox d n)) :
    B.card ≤ 2*d*(n : ℕ)^(d-1) := by
  classical
  rw [← Finset.card_image_of_injective B (liftSite_injective (d := d) (n := n))]
  apply lattice_boundary_card (n := n)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  exact liftSite_mem_exteriorBoundary (hB y hy)

private theorem torus_boundary_faces {y : Torus d n}
    (hy : y ∈ exteriorBoundary (torusInnerBox d n)) :
    ∃ i, y i = 0 ∨ y i = (((n : ℕ) : ℤ)-1 : ZMod n) := by
  obtain ⟨_, i, hi⟩ := lattice_inner_boundary_coordinate (liftSite_mem_exteriorBoundary hy)
  refine ⟨i, ?_⟩
  have hh : ((liftSite y i : ℤ) : ZMod n) = y i := by simp [liftSite]
  rcases hi with hi | hi
  · rw [hi, Int.cast_zero] at hh
    exact Or.inl hh.symm
  · exact Or.inr (by simpa using hh.symm.trans (congrArg (fun z : ℤ => (z : ZMod n)) hi))

theorem torus_boundary_ball_card (B : Finset (Torus d n)) (x : Torus d n) (k : ℕ)
    (hB : ∀ y ∈ B, y ∈ exteriorBoundary (torusInnerBox d n))
    (hball : ∀ y ∈ B, torusDistance x y ≤ k) :
    B.card ≤ 2*d*(2*k+1)^(d-1) := by
  let I := Finset.Icc (-(k : ℤ)) (k : ℤ)
  let D (i : Fin d) := I.image (fun z : ℤ => x i + (z : ZMod n))
  apply card_le_of_coordinate_faces B D 0 (((n : ℕ) : ℤ)-1 : ZMod n) (2*k+1)
  · intro i
    apply Finset.card_image_le.trans
    change I.card ≤ 2*k+1
    rw [Int.card_Icc]
    omega
  · intro y hy i
    have hsum : (∑ j, min (x j - y j).val (y j - x j).val) ≤ k := by
      have h := hball y hy
      unfold torusDistance at h
      exact_mod_cast h
    have hmin : min (x i - y i).val (y i - x i).val ≤ k :=
      (Finset.single_le_sum (f := fun j => min (x j - y j).val (y j - x j).val)
        (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hsum
    change y i ∈ I.image (fun z : ℤ => x i + (z : ZMod n))
    apply Finset.mem_image.mpr
    rcases min_le_iff.mp hmin with h | h
    · refine ⟨-((x i - y i).val : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
      ring
    · refine ⟨(y i - x i).val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      ring
  · exact fun y hy => torus_boundary_faces (hB y hy)

private theorem card_near_pairs {A : Type} [DecidableEq A] (B : Finset A)
    (near : A → A → Prop) [DecidableRel near] (m : ℕ)
    (h : ∀ x ∈ B, (B.filter (near x)).card ≤ m) :
    ((B ×ˢ B).filter (fun p => near p.1 p.2)).card ≤ B.card*m := by
  let F (x : A) := ({x} : Finset A) ×ˢ B.filter (near x)
  have hsub : (B ×ˢ B).filter (fun p => near p.1 p.2) ⊆ B.biUnion F := by
    intro p hp
    obtain ⟨hpB, hpnear⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hpB
    exact Finset.mem_biUnion.mpr ⟨p.1, hx,
      Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_filter.mpr ⟨hy, hpnear⟩⟩⟩
  calc
    _ ≤ (B.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ B, (F x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ B, m := Finset.sum_le_sum fun x hx => by simpa [F] using h x hx
    _ = _ := by simp

/-- Count of nearby ordered pairs on the lattice boundary. -/
theorem lattice_boundary_near_pairs_card (B : Finset (Lattice d)) (k : ℕ)
    (hB : ∀ x ∈ B, x ∈ exteriorBoundary (latticeInnerBox d n)) :
    ((B ×ˢ B).filter (fun p => latticeDistance p.1 p.2 ≤ k)).card ≤
      (2*d*(n : ℕ)^(d-1)) * (2*d*(2*k+1)^(d-1)) := by
  apply (card_near_pairs B (fun x y => latticeDistance x y ≤ k) _ ?_).trans
    (Nat.mul_le_mul_right _ (lattice_boundary_card B hB))
  intro x _
  exact lattice_boundary_ball_card _ x k
    (fun y hy => hB y (Finset.mem_filter.mp hy).1) (fun y hy => (Finset.mem_filter.mp hy).2)

/-- Count of nearby ordered pairs on the torus boundary, using cyclic distance. -/
theorem torus_boundary_near_pairs_card (B : Finset (Torus d n)) (k : ℕ)
    (hB : ∀ x ∈ B, x ∈ exteriorBoundary (torusInnerBox d n)) :
    ((B ×ˢ B).filter (fun p => torusDistance p.1 p.2 ≤ k)).card ≤
      (2*d*(n : ℕ)^(d-1)) * (2*d*(2*k+1)^(d-1)) := by
  apply (card_near_pairs B (fun x y => torusDistance x y ≤ k) _ ?_).trans
    (Nat.mul_le_mul_right _ (torus_boundary_card B hB))
  intro x _
  exact torus_boundary_ball_card _ x k
    (fun y hy => hB y (Finset.mem_filter.mp hy).1) (fun y hy => (Finset.mem_filter.mp hy).2)

theorem sum_exitWeight_le_one {R : Type} [AddGroup R] [One R] [DecidableEq R]
    (hd : 0 < d) (V : Set (Fin d → R)) {x : Fin d → R} (hx : x ∈ V)
    (B : Finset (Fin d → R)) (hB : (B : Set (Fin d → R)) = exteriorBoundary V) :
    ∑ y ∈ B, exitWeight V x y ≤ 1 := by
  have ha := abs_atExit_le hd V x hx (fun _ => 1) zero_lt_one (fun _ _ => by norm_num)
  have he := atExit_eq_finsetSum_exitWeight hd V x hx B (by rw [hB]) (fun _ => 1)
  simp only [mul_one] at he
  rw [← he]
  exact (le_abs_self _).trans ha

private theorem boundary_variance_from_count {A : Type} (B : Finset A) (w : A → ℝ)
    (G dist : A → A → ℝ) (k : ℕ) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hw : ∀ y ∈ B, 0 ≤ w y ∧ w y ≤ a) (hm : ∑ y ∈ B, w y ≤ 1)
    (hnear : ∀ y z : A, dist y z ≤ k → G y z ≤ b)
    (hfar : ∀ y z : A, (k : ℝ) < dist y z → G y z ≤ c)
    (N : ℕ) (hcount : (((B ×ˢ B).filter (fun p => dist p.1 p.2 ≤ k)).card : ℝ) ≤ N) :
    (∑ y ∈ B, ∑ z ∈ B, w y * w z * G y z) ≤ (N : ℝ) * (a^2*b) + c :=
  (boundary_variance_near_far B w G (fun p => dist p.1 p.2 ≤ k) ha hb hc hw hm
    (fun p _ hp => hnear p.1 p.2 hp)
    (fun p _ hp => hfar p.1 p.2 (lt_of_not_ge hp))).trans
      (add_le_add (mul_le_mul_of_nonneg_right hcount (by positivity)) le_rfl)

/-- The lattice variance bound with the near/far cutoff left explicit.
The Green bounds on the two ranges are supplied separately. -/
theorem lattice_boundary_variance_of_green (hd : 3 ≤ d) :
    ∃ C > 0, ∀ (n : ℕ+) (x : Torus d n), interior x →
      ∀ (B : Finset (Lattice d)), (B : Set (Lattice d)) = exteriorBoundary (latticeInnerBox d n) →
      ∀ (k : ℕ) (b c : ℝ), 0 ≤ b → 0 ≤ c →
        (∀ y z : Lattice d, latticeDistance y z ≤ k → latticeGreen y z ≤ b) →
        (∀ y z : Lattice d, (k : ℝ) < latticeDistance y z → latticeGreen y z ≤ c) →
        (∑ y ∈ B, ∑ z ∈ B, exitWeight (latticeInnerBox d n) (liftSite x) y *
          exitWeight (latticeInnerBox d n) (liftSite x) z * latticeGreen y z) ≤
        (((2*d*(n : ℕ)^(d-1)) * (2*d*(2*k+1)^(d-1)) : ℕ) : ℝ) *
          ((C / (((n : ℕ) : ℝ)^(3/4 : ℝ)/2)^(d-1))^2*b) + c := by
  obtain ⟨C, hC, h⟩ := lattice_inner_exitWeight_decay hd
  refine ⟨C, hC, fun n x hx B hB k b c hb hc hn hf => ?_⟩
  have hpos : 0 < ((n : ℕ) : ℝ)^(3/4 : ℝ)/2 := by positivity
  have hx' : liftSite x ∈ latticeInnerBox d n := interior_mem_innerBox hx
  have hmem (y) (hy : y ∈ B) : y ∈ exteriorBoundary (latticeInnerBox d n) := by
    rw [← hB]
    exact hy
  refine boundary_variance_from_count B _ latticeGreen latticeDistance k (by positivity) hb hc
    (fun y hy => ⟨exitWeight_nonneg _ _ _, (h n _ _ hx' (hmem y hy)).trans ?_⟩)
    (sum_exitWeight_le_one (by omega) _ hx' B hB) hn hf _ (by exact_mod_cast lattice_boundary_near_pairs_card B k hmem)
  exact div_le_div_of_nonneg_left hC.le (pow_pos hpos _)
    (pow_le_pow_left₀ hpos.le (interior_lattice_boundary_distance hx (hmem y hy)) _)

/-- The torus variance bound uses cyclic distance in the near/far split
and the lattice lift only for estimating the first-exit weights. -/
theorem torus_boundary_variance_of_green (hd : 3 ≤ d) :
    ∃ C > 0, ∀ (n : ℕ+) (x : Torus d n), interior x →
      ∀ (B : Finset (Torus d n)), (B : Set (Torus d n)) = exteriorBoundary (torusInnerBox d n) →
      ∀ (k : ℕ) (b c : ℝ), 0 ≤ b → 0 ≤ c →
        (∀ y z : Torus d n, torusDistance y z ≤ k → torusGreen y z ≤ b) →
        (∀ y z : Torus d n, (k : ℝ) < torusDistance y z → torusGreen y z ≤ c) →
        (∑ y ∈ B, ∑ z ∈ B, exitWeight (torusInnerBox d n) x y *
          exitWeight (torusInnerBox d n) x z * torusGreen y z) ≤
        (((2*d*(n : ℕ)^(d-1)) * (2*d*(2*k+1)^(d-1)) : ℕ) : ℝ) *
          ((C / (((n : ℕ) : ℝ)^(3/4 : ℝ)/2)^(d-1))^2*b) + c := by
  obtain ⟨C, hC, h⟩ := torus_inner_exitWeight_decay hd
  refine ⟨C, hC, fun n x hx B hB k b c hb hc hn hf => ?_⟩
  have hpos : 0 < ((n : ℕ) : ℝ)^(3/4 : ℝ)/2 := by positivity
  have hx' := interior_mem_innerBox hx
  have hmem (y) (hy : y ∈ B) : y ∈ exteriorBoundary (torusInnerBox d n) := by
    rw [← hB]
    exact hy
  refine boundary_variance_from_count B _ torusGreen torusDistance k (by positivity) hb hc
    (fun y hy => ⟨exitWeight_nonneg _ _ _, (h n _ _ hx' (hmem y hy)).trans ?_⟩)
    (sum_exitWeight_le_one (by omega) _ hx' B hB) hn hf _ (by exact_mod_cast torus_boundary_near_pairs_card B k hmem)
  exact div_le_div_of_nonneg_left hC.le (pow_pos hpos _)
    (pow_le_pow_left₀ hpos.le (interior_lattice_boundary_distance hx
      (liftSite_mem_exteriorBoundary (hmem y hy))) _)

end ZeroAverageGFF
