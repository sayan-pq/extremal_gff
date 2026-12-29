module
public import ZeroAverageGFF.GridDensity
public import ZeroAverageGFF.LatticeCovariance

/-! # The local error terms in the lattice Stein–Chen argument -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace ZeroAverageGFF
variable {d : ℕ} {n : ℕ+}

/-- The local neighborhood used in the lattice Poisson approximation. -/
def latticeDependenceNeighbors (I : Finset (Torus d n)) (x : Torus d n) (r : ℝ) :
    Finset (Torus d n) := by
  classical
  exact I.filter fun y => ∀ i, |((liftSite y i : ℤ) : ℝ) - ((liftSite x i : ℤ) : ℝ)| ≤ r

theorem latticeDependenceNeighbors_card (I : Finset (Torus d n)) (x : Torus d n) (r : ℝ) :
    (latticeDependenceNeighbors I x r).card ≤ (2 * ⌈r⌉₊ + 1)^d := by
  classical
  let k := ⌈r⌉₊
  let D (i : Fin d) := Finset.Icc (liftSite x i - (k : ℤ)) (liftSite x i + (k : ℤ))
  have hsub : (latticeDependenceNeighbors I x r).image liftSite ⊆ Fintype.piFinset D := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    rw [Fintype.mem_piFinset]
    intro i
    have h := (Finset.mem_filter.mp hz).2 i
    have hh := abs_le.mp (h.trans (Nat.le_ceil r))
    apply Finset.mem_Icc.mpr
    exact ⟨by exact_mod_cast (show (liftSite x i : ℝ) - (k : ℝ) ≤ (liftSite z i : ℝ) by
        linarith only [hh.1]),
      by exact_mod_cast (show (liftSite z i : ℝ) ≤ (liftSite x i : ℝ) + (k : ℝ) by
        linarith only [hh.2])⟩
  rw [← Finset.card_image_of_injective _ (liftSite_injective (d := d) (n := n))]
  apply (Finset.card_le_card hsub).trans
  have hD (i : Fin d) : (D i).card = 2*k+1 := by
    simp only [D, Int.card_Icc]
    omega
  simp [Fintype.card_piFinset, hD, k]

/-- The first Stein–Chen error is bounded by the number of sites times
the maximum neighborhood size times the square of the one-site bound. -/
theorem steinChen_b1_le {S : Type} (I : Finset S) (B : S → Finset S) (p : S → ℝ)
    (a : ℝ) (m : ℕ) (ha : 0 ≤ a) (hB : ∀ x ∈ I, (B x).card ≤ m)
    (hp : ∀ x ∈ I, 0 ≤ p x ∧ p x ≤ a)
    (hsub : ∀ x ∈ I, B x ⊆ I) :
    (∑ x ∈ I, ∑ y ∈ B x, p x * p y) ≤ (I.card : ℝ) * (m : ℝ) * a^2 := by
  calc
    _ ≤ ∑ x ∈ I, ∑ _y ∈ B x, a^2 := by
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum
      intro y hy
      rw [sq]
      exact mul_le_mul (hp x hx).2 (hp y (hsub x hx hy)).2 (hp y (hsub x hx hy)).1 ha
    _ ≤ ∑ _x ∈ I, (m : ℝ)*a^2 := by
      apply Finset.sum_le_sum
      intro x hx
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB x hx) (sq_nonneg a)
    _ = _ := by simp [mul_assoc]

/-- The estimate of b₁ in (11) for any one-site events contained in a
common threshold exceedance. The radius is the paper's (log N)^(2+2ε). -/
theorem lattice_steinChen_b1_tendsto_zero (hd : 3 ≤ d)
    {P : LatticeLaw d} (hP : IsGFF latticeGreen P) (z ε : ℝ) (hε : 0 < ε)
    (I : (n : ℕ+) → Finset (Torus d n))
    (E : (n : ℕ+) → Torus d n → Set (Lattice d → ℝ))
    (hE : ∀ n x, E n x ⊆ {ω | threshold d n z < ω (liftSite x)}) :
    Tendsto (fun n : ℕ+ =>
      ∑ x ∈ I n, ∑ y ∈ latticeDependenceNeighbors (I n) x
          (Real.log (((n : ℕ) : ℝ)^d)^(2+2*ε)),
        prob P (E n x) * prob P (E n y)) atTop (𝓝 0) := by
  let N (n : ℕ+) := ((n : ℕ) : ℝ)^d
  let q := 2+2*ε
  let C := Real.exp (-z)+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hN : Tendsto N atTop atTop :=
    (tendsto_pow_atTop (show d ≠ 0 by omega)).comp tendsto_side
  have hlog := (isLittleO_log_rpow_rpow_atTop (q*(d : ℝ)) (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.comp hN
  have hlim := hlog.const_mul ((5 : ℝ)^d*C^2)
  rw [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg measureReal_nonneg
  · filter_upwards [(lattice_site_exceedance_limit hd hP (fun _ => 0) z).eventually
        (eventually_lt_nhds (show Real.exp (-z) < C by dsimp [C]; linarith)),
      (tendsto_log_size hd).eventually (eventually_ge_atTop 1)] with n hp hL
    let r := Real.log (N n)^q
    let k := ⌈r⌉₊
    have hNpos : 0 < N n := by dsimp [N]; positivity
    have hr : 1 ≤ r := Real.one_le_rpow hL (by dsimp [q]; positivity)
    have hk : 2*(k : ℝ)+1 ≤ 5*r := by
      have hh : (k : ℝ) < r+1 := Nat.ceil_lt_add_one (by linarith only [hr])
      linarith only [hh, hr]
    have htail (x : Torus d n) :
        prob P {ω | threshold d n z < ω (liftSite x)} =
        prob P {ω | threshold d n z < ω 0} := by
      have he (y : Lattice d) : prob P {ω | threshold d n z < ω y} =
          (gaussianReal 0 (variance d).toNNReal).real (Set.Ioi (threshold d n z)) := by
        rw [← lattice_site_law hP y,
          map_measureReal_apply_of_aemeasurable (measurable_pi_apply y).aemeasurable measurableSet_Ioi]
        rfl
      rw [he, he]
    have hprob (x : Torus d n) : prob P (E n x) ≤ C / N n := by
      apply (measureReal_mono (hE n x)).trans
      change prob P {ω | threshold d n z < ω (liftSite x)} ≤ _
      rw [htail, le_div_iff₀ hNpos, mul_comm]
      exact hp.le
    have hcard : ((I n).card : ℝ) ≤ N n := by
      have h := Finset.card_le_univ (I n)
      have h' : (I n).card ≤ (n : ℕ)^d := by simpa [Torus, Fintype.card_fun] using h
      dsimp [N]
      exact_mod_cast h'
    calc
      _ ≤ ((I n).card : ℝ)*(((2*k+1)^d : ℕ) : ℝ)*(C/N n)^2 :=
        steinChen_b1_le _ _ _ _ _ (by positivity)
          (fun x _ => latticeDependenceNeighbors_card (I n) x r)
          (fun x _ => ⟨measureReal_nonneg, hprob x⟩)
          (fun _ _ => Finset.filter_subset _ _)
      _ ≤ N n * (5*r)^d * (C/N n)^2 := by push_cast; gcongr
      _ = _ := by
        change _ = 5^d*C^2 * (Real.log (N n)^(q*(d : ℝ)) / (N n)^1)
        rw [mul_pow, ← Real.rpow_natCast r, show r = Real.log (N n)^q from rfl,
          ← Real.rpow_mul (zero_le_one.trans hL), Real.rpow_one, div_pow]
        field_simp
        ring

private theorem lattice_transition_one_bounds (x y : Lattice d) :
    transition 1 x x = 0 ∧ transition 1 x y ≤ 1/2 := by
  classical
  have hne (i : Fin d) : x + Pi.single i (1 : ℤ) ≠ x - Pi.single i 1 := by
    intro h
    have he := congrFun h i
    change x i + (Pi.single i (1 : ℤ) : Lattice d) i = x i - (Pi.single i (1 : ℤ) : Lattice d) i at he
    rw [Pi.single_eq_same] at he
    omega
  have ha (i : Fin d) : x + Pi.single i (1 : ℤ) ≠ x := by
    intro h
    have he := congrFun h i
    change x i + (Pi.single i (1 : ℤ) : Lattice d) i = x i at he
    rw [Pi.single_eq_same] at he
    omega
  have hb (i : Fin d) : x - Pi.single i (1 : ℤ) ≠ x := by
    intro h
    have he := congrFun h i
    change x i - (Pi.single i (1 : ℤ) : Lattice d) i = x i at he
    rw [Pi.single_eq_same] at he
    omega
  simp only [transition_succ 0, transition_zero, step]
  constructor
  · simp [ha, hb]
  · have h (i : Fin d) :
        (if x + Pi.single i 1 = y then (1 : ℝ) else 0) +
          (if x - Pi.single i 1 = y then 1 else 0) ≤ 1 := by
      by_cases hh : x + Pi.single i (1 : ℤ) = y
      · have hh' : x - Pi.single i (1 : ℤ) ≠ y := fun e => hne i (hh.trans e.symm)
        simp [hh, hh']
      · simp [hh]
        split <;> norm_num
    apply (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)).trans
    simpa using (show (d : ℝ) / (2*d) ≤ 1/2 by
      by_cases hd : d = 0
      · simp [hd]
      · field_simp; norm_num)

private theorem paired_transition_offdiag_le (hd : 0 < d) (k : ℕ) (x y : Lattice d) :
    transition (k+k) x y + transition (k+k+1) x y ≤
      transition (k+k) (0 : Lattice d) 0 + transition (k+k+1) (0 : Lattice d) 0 := by
  classical
  let I : Finset (Lattice d) := {x,y}
  let e (b : Bool) : I := if b then ⟨x, by simp [I]⟩ else ⟨y, by simp [I]⟩
  let M : Matrix Bool Bool ℝ := fun i j =>
    transition (k+k) (e i).val (e j).val + transition (k+k+1) (e i).val (e j).val
  have hM : M.PosSemidef := (lattice_paired_transition_posSemidef hd k I).submatrix e
  have h := hM.dotProduct_mulVec_nonneg (fun b => if b then (1 : ℝ) else -1)
  simp [Matrix.mulVec, dotProduct, M, e,
    transition_symm _ y x] at h
  have hdiag (j : ℕ) (z : Lattice d) : transition j z z = transition j (0 : Lattice d) 0 := by
    simpa using transition_translate j (0 : Lattice d) 0 z
  rw [hdiag (k+k) x, hdiag (k+k+1) x, hdiag (k+k) y, hdiag (k+k+1) y] at h
  linarith only [h]

/-- A uniform strict covariance gap at distinct lattice sites. This
supplies the strict exponent in the two-site exceedance estimate. -/
theorem latticeGreen_offdiag_gap (hd : 3 ≤ d) {x y : Lattice d} (hxy : x ≠ y) :
    latticeGreen x y ≤ variance d - 1/2 := by
  let D (k : ℕ) := transition k (0 : Lattice d) 0 - transition k x y
  have hpair (k : ℕ) : 0 ≤ D (k+k) + D (k+k+1) := by
    have h := paired_transition_offdiag_le (by omega : 0 < d) k x y
    dsimp only [D]
    linarith only [h]
  have h₀ : (1 : ℝ)/2 ≤ D 0 + D 1 := by
    simp [D, transition_zero, hxy, (lattice_transition_one_bounds (0 : Lattice d) 0).1]
    linarith only [(lattice_transition_one_bounds x y).2]
  have hsum (m : ℕ) : (1 : ℝ)/2 ≤ ∑ k ∈ Finset.range (m+m+2), D k := by
    induction m with
    | zero => simpa [sum_range_succ] using h₀
    | succ m ih =>
      rw [show (m+1)+(m+1)+2 = (m+m+2)+1+1 by omega, sum_range_succ, sum_range_succ]
      have h := hpair (m+1)
      rw [show m+1+(m+1) = m+m+2 by omega] at h
      linarith only [ih,h]
  have ht := ((summable_transition hd (0 : Lattice d) 0).sub
    (summable_transition hd x y)).hasSum.tendsto_sum_nat.comp
    (tendsto_atTop_mono (fun m : ℕ => show m ≤ m+m+2 by omega) tendsto_id)
  have hh := ge_of_tendsto ht (Eventually.of_forall hsum)
  rw [(summable_transition hd (0 : Lattice d) 0).tsum_sub
    (summable_transition hd x y)] at hh
  change (1 : ℝ)/2 ≤ variance d - latticeGreen x y at hh
  linarith only [hh]

/-- The two-site bound obtained by applying exponential Markov to the sum
of the two centered Gaussian coordinates. -/
theorem lattice_pair_tail (hd : 3 ≤ d) {P : LatticeLaw d} (hP : IsGFF latticeGreen P)
    {x y : Lattice d} (hxy : x ≠ y) {u : ℝ} (hu : 0 ≤ u) :
    prob P {ω | u < ω x ∧ u < ω y} ≤ Real.exp (-u^2/(2*variance d - 1/2)) := by
  let X (ω : Lattice d → ℝ) := ω x + ω y
  let v := variance d
  let c := 2*v - 1/2
  have hc : 0 < c := by dsimp [c,v]; linarith only [variance_one_le hd]
  have hX : HasGaussianLaw X P.toMeasure := hP.gaussian.hasGaussianLaw_fun_add
  have hx := (hP.gaussian.hasGaussianLaw_eval x).memLp_two
  have hy := (hP.gaussian.hasGaussianLaw_eval y).memLp_two
  have hmean : (∫ ω, X ω ∂P.toMeasure) = 0 := by
    dsimp [X]
    rw [integral_add (hx.integrable (by norm_num)) (hy.integrable (by norm_num)),
      hP.centered, hP.centered, add_zero]
  have hvar : Var[X; P.toMeasure] ≤ 2*c := by
    rw [variance_eq_integral hX.aemeasurable, hmean]
    simp only [sub_zero, X, add_sq]
    have hxx : Integrable (fun ω : Lattice d → ℝ => (ω x)^2) P.toMeasure := by
      convert hx.integrable_mul hx using 1
      funext ω
      exact sq _
    have hyy : Integrable (fun ω : Lattice d → ℝ => (ω y)^2) P.toMeasure := by
      convert hy.integrable_mul hy using 1
      funext ω
      exact sq _
    have hxy' : Integrable (fun ω : Lattice d → ℝ => 2*(ω x*ω y)) P.toMeasure :=
      (hx.integrable_mul hy).const_mul _
    simp only [mul_assoc]
    change (∫ ω : Lattice d → ℝ, ((fun ω : Lattice d → ℝ => (ω x)^2) +
      (fun ω : Lattice d → ℝ => 2*(ω x*ω y))) ω + (ω y)^2 ∂P.toMeasure) ≤ _
    rw [integral_add (hxx.add hxy') hyy]
    simp only [Pi.add_apply]
    rw [integral_add hxx hxy', integral_const_mul]
    simp only [sq, hP.covariance, latticeGreen_self]
    dsimp [c,v]
    linarith only [latticeGreen_offdiag_gap hd hxy]
  let t := u/c
  have ht : 0 ≤ t := div_nonneg hu hc.le
  have hm : mgf X P.toMeasure t = Real.exp (Var[X; P.toMeasure]*t^2/2) := by
    rw [← mgf_id_map hX.aemeasurable, hX.map_eq_gaussianReal, mgf_id_gaussianReal,
      Real.coe_toNNReal _ (variance_nonneg _ _), hmean]
    ring_nf
  have hp := (Real.exp_pos _).trans_eq hm.symm
  calc
    _ ≤ prob P {ω | 2*u ≤ X ω} := measureReal_mono (fun ω h => by
      change 2*u ≤ ω x + ω y
      exact (two_mul u).trans_le (add_le_add h.1.le h.2.le))
    _ ≤ Real.exp (-t*(2*u)) * mgf X P.toMeasure t :=
      measure_ge_le_exp_mul_mgf _ ht (mgf_pos_iff.mp hp)
    _ ≤ Real.exp (-t*(2*u) + 2*c*t^2/2) := by
      rw [hm, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr hvar) (sq_nonneg t)]
    _ = _ := by
      congr 1
      change -(u/c)*(2*u)+2*c*(u/c)^2/2 = -u^2/c
      field_simp [hc.ne']
      ring

theorem lattice_pair_exceedance_polynomial (hd : 3 ≤ d) {P : LatticeLaw d}
    (hP : IsGFF latticeGreen P) (z : ℝ) :
    ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ+ in atTop, ∀ x y : Lattice d, x ≠ y →
      prob P {ω | threshold d n z < ω x ∧ threshold d n z < ω y} ≤
        (((n : ℕ) : ℝ)^d)^(-(1+δ)) := by
  let L (n : ℕ+) := Real.log (((n : ℕ) : ℝ)^d)
  let v := variance d
  let c := 2*v - 1/2
  have hc : 0 < c := by dsimp [c,v]; linarith only [variance_one_le hd]
  have hv : 0 < v := variance_pos hd
  let δ := 1/(4*c)
  have hδ : 0 < δ := by positivity
  have hkey : c*(1+δ) = 2*v - 1/4 := by
    dsimp [δ]
    field_simp [hc.ne']
    dsimp [c]
    ring
  have hL := tendsto_log_size hd
  have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  let C := Real.log (4*Real.pi) - 2*z
  have hconst := (tendsto_inv_atTop_zero.comp hL).const_mul C
  rw [mul_zero] at hconst
  have hsmall := (hlog.add hconst).const_mul v
  simp only [add_zero,mul_zero] at hsmall
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [threshold_pos hd z, threshold_sq_lower hd z,
    hsmall.eventually (eventually_lt_nhds (show (0 : ℝ) < 1/4 by norm_num)),
    hL.eventually (eventually_gt_atTop 0)] with n hpos hsq hb hLp
  have hh : v*(Real.log (L n) + C) < L n/4 := by
    change v*(Real.log (L n)/L n + C*(L n)⁻¹) < 1/4 at hb
    rw [← div_eq_mul_inv, ← add_div, ← mul_div_assoc, div_lt_iff₀ hLp] at hb
    linarith only [hb]
  intro x y hxy
  apply (lattice_pair_tail hd hP hxy hpos.le).trans
  rw [Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.mpr
  change -(threshold d n z ^ 2) / c ≤ L n * -(1+δ)
  rw [div_le_iff₀ hc]
  change v * (2*L n - (Real.log (L n) + Real.log (4*Real.pi)) + 2*z) ≤
    threshold d n z ^ 2 at hsq
  have he : (-(1+δ) * L n) * c = -(c*(1+δ))*L n := by ring
  rw [mul_comm (L n), he, hkey]
  dsimp [C] at hh
  linarith only [hh, hsq]

/-- The second Stein–Chen error vanishes using the strict two-site exponent
and the same polylogarithmic neighborhood count as in the first error. -/
theorem lattice_steinChen_b2_tendsto_zero (hd : 3 ≤ d)
    {P : LatticeLaw d} (hP : IsGFF latticeGreen P) (z ε : ℝ) (hε : 0 < ε)
    (I : (n : ℕ+) → Finset (Torus d n))
    (E : (n : ℕ+) → Torus d n → Set (Lattice d → ℝ))
    (hE : ∀ n x, E n x ⊆ {ω | threshold d n z < ω (liftSite x)}) :
    Tendsto (fun n : ℕ+ =>
      ∑ x ∈ I n, ∑ y ∈ (latticeDependenceNeighbors (I n) x
          (Real.log (((n : ℕ) : ℝ)^d)^(2+2*ε))).erase x,
        prob P (E n x ∩ E n y)) atTop (𝓝 0) := by
  classical
  obtain ⟨δ, hδ, hb⟩ := lattice_pair_exceedance_polynomial hd hP z
  let N (n : ℕ+) := ((n : ℕ) : ℝ)^d
  let q := 2+2*ε
  have hN : Tendsto N atTop atTop :=
    (tendsto_pow_atTop (show d ≠ 0 by omega)).comp tendsto_side
  have hlog := (isLittleO_log_rpow_rpow_atTop (q*(d : ℝ)) hδ).tendsto_div_nhds_zero.comp hN
  have hlim := hlog.const_mul ((5 : ℝ)^d)
  rw [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => measureReal_nonneg
  · filter_upwards [hb, (tendsto_log_size hd).eventually (eventually_ge_atTop 1)] with n hbn hL
    let r := Real.log (N n)^q
    let k := ⌈r⌉₊
    let w := (N n)^(-(1+δ))
    have hNpos : 0 < N n := by dsimp [N]; positivity
    have hw : 0 ≤ w := Real.rpow_nonneg hNpos.le _
    have hr : 1 ≤ r := Real.one_le_rpow hL (by dsimp [q]; positivity)
    have hk : 2*(k : ℝ)+1 ≤ 5*r := by
      have hh : (k : ℝ) < r+1 := Nat.ceil_lt_add_one (by linarith only [hr])
      linarith only [hh, hr]
    have hcard : ((I n).card : ℝ) ≤ N n := by
      have h := Finset.card_le_univ (I n)
      have h' : (I n).card ≤ (n : ℕ)^d := by simpa [Torus, Fintype.card_fun] using h
      dsimp [N]
      exact_mod_cast h'
    calc
      _ ≤ ∑ x ∈ I n, ∑ _y ∈ (latticeDependenceNeighbors (I n) x r).erase x, w := by
        apply Finset.sum_le_sum
        intro x hx
        apply Finset.sum_le_sum
        intro y hy
        have hxy := (Finset.ne_of_mem_erase hy).symm
        have hsub : E n x ∩ E n y ⊆
            {ω | threshold d n z < ω (liftSite x) ∧ threshold d n z < ω (liftSite y)} :=
          fun ω h => ⟨hE n x h.1, hE n y h.2⟩
        exact (measureReal_mono hsub).trans (hbn _ _ (fun h => hxy (liftSite_injective h)))
      _ ≤ ∑ _x ∈ I n, ((5*r)^d)*w := by
        apply Finset.sum_le_sum
        intro x _
        simp only [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ hw
        have hh := (Finset.card_erase_le (s := latticeDependenceNeighbors (I n) x r) (a := x)).trans
          (latticeDependenceNeighbors_card (I n) x r)
        have hh' : (((latticeDependenceNeighbors (I n) x r).erase x).card : ℝ) ≤
            (2*(k : ℝ)+1)^d := by exact_mod_cast hh
        exact hh'.trans (pow_le_pow_left₀ (by positivity) hk _)
      _ ≤ N n * (5*r)^d * w := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by
        change N n * (5*r)^d * (N n)^(-(1+δ)) =
          5^d * (Real.log (N n)^(q*(d : ℝ)) / (N n)^δ)
        have hpow : N n * (N n)^(-(1+δ)) = ((N n)^δ)⁻¹ := by
          conv_lhs => arg 1; rw [← Real.rpow_one (N n)]
          rw [← Real.rpow_add hNpos, show (1 : ℝ) + -(1+δ) = -δ by ring,
            Real.rpow_neg hNpos.le]
        rw [mul_pow, ← Real.rpow_natCast r, show r = Real.log (N n)^q from rfl,
          ← Real.rpow_mul (zero_le_one.trans hL)]
        rw [show N n * (5^d * Real.log (N n)^(q*(d : ℝ))) * (N n)^(-(1+δ)) =
          (N n * (N n)^(-(1+δ))) * (5^d * Real.log (N n)^(q*(d : ℝ))) by ring, hpow]
        ring

end ZeroAverageGFF
