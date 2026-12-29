module
public import ZeroAverageGFF.BoundaryPairs
public import ZeroAverageGFF.DiagonalRate
public import ZeroAverageGFF.TorusDecay
public import ZeroAverageGFF.LatticeCovariance

/-! # Green estimates for the boundary variance bounds -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace ZeroAverageGFF
variable {d : ℕ}

private theorem gff_covariance_le_diagonal {S : Type} {G : S → S → ℝ}
    {P : ProbabilityMeasure (S → ℝ)} (hP : IsGFF G P)
    (x y : S) : G x y ≤ (G x x + G y y)/2 := by
  have hx := (hP.gaussian.hasGaussianLaw_eval x).memLp_two
  have hy := (hP.gaussian.hasGaussianLaw_eval y).memLp_two
  have h : 0 ≤ ∫ ω : S → ℝ, (ω x - ω y)^2 ∂P.toMeasure :=
    integral_nonneg fun _ => sq_nonneg _
  have hd : (fun ω : S → ℝ => (ω x - ω y)^2) =
      fun ω => (ω x * ω x + ω y * ω y) - (2 : ℝ) * (ω x * ω y) := by
    funext ω
    ring
  rw [hd] at h
  let X (ω : S → ℝ) := ω x
  let Y (ω : S → ℝ) := ω y
  change 0 ≤ ∫ ω, (X*X + Y*Y) ω - (2 : ℝ) * (X*Y) ω ∂P.toMeasure at h
  change MemLp X 2 P.toMeasure at hx
  change MemLp Y 2 P.toMeasure at hy
  rw [integral_sub ((hx.integrable_mul hx).add (hy.integrable_mul hy))
    ((hx.integrable_mul hy).const_mul 2)] at h
  simp only [Pi.add_apply] at h
  rw [integral_add (hx.integrable_mul hx) (hy.integrable_mul hy), integral_const_mul] at h
  simp only [Pi.mul_apply, X, Y, hP.covariance] at h
  linarith only [h]

theorem latticeGreen_le_variance (hd : 3 ≤ d) (x y : Lattice d) :
    latticeGreen x y ≤ variance d := by
  obtain ⟨P,hP⟩ := lattice_gff_exists d hd
  simpa using gff_covariance_le_diagonal hP x y

theorem torusGreen_le_diagonal (hd : 3 ≤ d) {n : ℕ+} (x y : Torus d n) :
    torusGreen x y ≤ torusGreen (0 : Torus d n) 0 := by
  obtain ⟨P,hP⟩ := torusExistence d hd
  rw [← add_self_div_two (torusGreen (0 : Torus d n) 0)]
  simpa only [torusGreen_self] using gff_covariance_le_diagonal (hP n) x y

/-- The lattice Green estimate on pairs beyond the cutoff. -/
theorem latticeGreen_far (hd : 3 ≤ d) :
    ∃ C > 0, ∀ (k : ℕ), 0 < k → ∀ y z : Lattice d,
      (k : ℝ) < latticeDistance y z → latticeGreen y z ≤ C/(k : ℝ)^(d-2) := by
  obtain ⟨c, C, hc, hC, h⟩ := lemma_2_4 d hd
  refine ⟨C, hc.trans_le hC, fun k hk y z hz => ?_⟩
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk
  have hneq : y ≠ z := by
    intro he
    subst z
    simp [latticeDistance] at hz
    linarith only [hz, hkp]
  exact (h y z hneq).2.trans (div_le_div_of_nonneg_left (hc.trans_le hC).le
    (pow_pos hkp _) (pow_le_pow_left₀ hkp.le hz.le _))

/-- The torus Green estimate on the far range, with its exponential
remainder bounded by a power of the side length. -/
theorem torusGreen_far_eventually (hd : 3 ≤ d) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ n : ℕ+ in atTop,
      ∀ k : ℕ, 0 < k → ∀ y z : Torus d n,
        (k : ℝ) < torusDistance y z →
        torusGreen y z ≤ C * Real.log ((n : ℕ) : ℝ)^(3*(d : ℝ)/2)/(k : ℝ)^(d-2) +
          D / ((n : ℕ) : ℝ)^(d-2) := by
  obtain ⟨C, D, c, hC, hD, hc, h⟩ := lemma_2_7 d hd
  refine ⟨C, D, hC, hD, ?_⟩
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_side).eventually
      (eventually_ge_atTop (max 1 (((3*d+1 : ℕ) : ℝ) / c)))] with n hl
  let r := ((n : ℕ) : ℝ)
  have hr : 0 < r := by dsimp [r]; exact_mod_cast n.pos
  have hlog : 0 ≤ Real.log r := zero_le_one.trans ((le_max_left _ _).trans hl)
  have hrem := exponential_remainder hd hr hlog hc ((le_max_right _ _).trans hl)
  intro k hk y z hz
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk
  have hneq : y ≠ z := by
    intro he
    subst z
    simp [torusDistance] at hz
    linarith only [hz, hkp]
  apply (le_abs_self _).trans ((h n y z hneq).trans ?_)
  apply add_le_add
  · exact div_le_div_of_nonneg_left (by positivity) (pow_pos hkp _)
      (pow_le_pow_left₀ hkp.le hz.le _)
  · change D * r * (r * Real.log r)^(d+1) * Real.exp (-c * Real.log r^2) ≤ _
    rw [show D * r * (r * Real.log r)^(d+1) * Real.exp (-c * Real.log r^2) =
      D * (r * (r * Real.log r)^(d+1) * Real.exp (-c * Real.log r^2)) by ring, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left hrem hD.le

/-- The cutoff exponent in Abächerli's near/far balance at δ = 3/4. -/
def boundaryCutoffExponent (d : ℕ) : ℝ :=
  ((d : ℝ)-1) / (2*(2*(d : ℝ)-3))

theorem boundaryCutoffExponent_bounds (hd : 3 ≤ d) :
    0 < boundaryCutoffExponent d ∧ boundaryCutoffExponent d < 1 := by
  have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
  unfold boundaryCutoffExponent
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem boundaryCutoffExponent_balance (hd : 3 ≤ d) :
    (boundaryCutoffExponent d - 1/2) * ((d : ℝ)-1) =
      -boundaryCutoffExponent d * ((d : ℝ)-2) := by
  have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
  unfold boundaryCutoffExponent
  let v : ℝ := 2*(d : ℝ)-3
  have hv : v ≠ 0 := by dsimp [v]; linarith
  change (((d : ℝ)-1)/(2*v)-1/2)*((d : ℝ)-1) =
    -(((d : ℝ)-1)/(2*v))*((d : ℝ)-2)
  field_simp [hv]
  dsimp [v]
  ring

/-- At the chosen cutoff, the product of the nearby-pair count and the
squared exit-weight bound has the balanced power of the side length. -/
theorem boundary_near_factor (hd : 3 ≤ d) {r C : ℝ} (hr : 1 ≤ r) ( _hC : 0 ≤ C) :
    let γ := boundaryCutoffExponent d
    let k := ⌈r^γ⌉₊
    (2*(d : ℝ)*r^(d-1)) * (2*(d : ℝ)*(2*(k : ℝ)+1)^(d-1)) *
      (C / (r^(3/4 : ℝ)/2)^(d-1))^2 ≤
      (2*(d : ℝ))^2 * 5^(d-1) * (C*2^(d-1))^2 / r^(γ*((d : ℝ)-2)) := by
  dsimp only
  let γ := boundaryCutoffExponent d
  let k := ⌈r^γ⌉₊
  have hrp : 0 < r := zero_lt_one.trans_le hr
  have hγ := (boundaryCutoffExponent_bounds hd).1
  have hrg : 1 ≤ r^γ := Real.one_le_rpow hr hγ.le
  have hk : 2*(k : ℝ)+1 ≤ 5*r^γ := by
    have hh : (k : ℝ) < r^γ+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hh, hrg]
  change (2*(d : ℝ)*r^(d-1)) * (2*(d : ℝ)*(2*(k : ℝ)+1)^(d-1)) *
      (C / (r^(3/4 : ℝ)/2)^(d-1))^2 ≤ _
  calc
    _ ≤ (2*(d : ℝ)*r^(d-1)) * (2*(d : ℝ)*(5*r^γ)^(d-1)) *
        (C / (r^(3/4 : ℝ)/2)^(d-1))^2 := by gcongr
    _ = _ := by
      let m : ℝ := (d : ℝ)-1
      have hm : ((d-1 : ℕ) : ℝ) = m := by dsimp [m]; rw [Nat.cast_sub (by omega)]; norm_num
      rw [mul_pow, div_pow (r^(3/4 : ℝ)) 2, div_div_eq_mul_div, div_pow]
      have e (a : ℝ) : (r^a)^(d-1) = r^(a*m) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hrp.le, hm]
      rw [e, e, ← Real.rpow_natCast r, hm, ← Real.rpow_natCast (r^((3/4 : ℝ)*m)),
        ← Real.rpow_mul hrp.le]
      have hbalance : m + γ*m - ((3/4 : ℝ)*m)*2 = -(γ*((d : ℝ)-2)) := by
        have h := boundaryCutoffExponent_balance hd
        change (γ-1/2)*m = -γ*((d : ℝ)-2) at h
        linarith only [h]
      have he : (r^m * r^(γ*m)) / r^((3/4 : ℝ)*m*2) = 1 / r^(γ*((d : ℝ)-2)) := by
        rw [← Real.rpow_add hrp, ← Real.rpow_sub hrp, hbalance, Real.rpow_neg hrp.le, one_div]
      norm_num only [Nat.cast_ofNat]
      calc
        _ = ((2*(d : ℝ))^2 * 5^(d-1) * (C*2^(d-1))^2) *
            (r^m * r^(γ*m) / r^((3/4 : ℝ)*m*2)) := by ring
        _ = _ := by rw [he]; ring

/-- The lattice variance estimate with the balanced polynomial rate. -/
theorem lattice_boundary_variance_rate (hd : 3 ≤ d) :
    ∃ A > 0, ∀ (n : ℕ+) (x : Torus d n), interior x →
      ∀ B : Finset (Lattice d),
        (B : Set (Lattice d)) = exteriorBoundary (latticeInnerBox d n) →
        (∑ y ∈ B, ∑ z ∈ B, exitWeight (latticeInnerBox d n) (liftSite x) y *
          exitWeight (latticeInnerBox d n) (liftSite x) z * latticeGreen y z) ≤
          A / ((n : ℕ) : ℝ)^(boundaryCutoffExponent d*((d : ℝ)-2)) := by
  obtain ⟨C, hC, hs⟩ := lattice_boundary_variance_of_green hd
  obtain ⟨D, hD, hf⟩ := latticeGreen_far hd
  let B₀ := (2*(d : ℝ))^2 * 5^(d-1) * (C*2^(d-1))^2
  have hv := variance_pos hd
  refine ⟨B₀*variance d + D, by dsimp [B₀]; positivity, fun n x hx B hB => ?_⟩
  let r := ((n : ℕ) : ℝ)
  let γ := boundaryCutoffExponent d
  let k := ⌈r^γ⌉₊
  have hr : 1 ≤ r := by dsimp [r]; exact_mod_cast n.pos
  have hrp : 0 < r := zero_lt_one.trans_le hr
  have hγ := (boundaryCutoffExponent_bounds hd).1
  have hk : r^γ ≤ (k : ℝ) := Nat.le_ceil _
  have hkp : 0 < k := by exact_mod_cast (show (0 : ℝ) < k from (Real.rpow_pos_of_pos hrp _).trans_le hk)
  have hfar : D/(k : ℝ)^(d-2) ≤ D/r^(γ*((d : ℝ)-2)) := by
    have he : (r^γ)^(d-2) = r^(γ*((d : ℝ)-2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hrp.le, Nat.cast_sub (by omega)]
      norm_num
    rw [← he]
    exact div_le_div_of_nonneg_left hD.le (by positivity)
      (pow_le_pow_left₀ (Real.rpow_nonneg hrp.le _) hk _)
  have hnear := boundary_near_factor hd hr hC.le
  change (2*(d : ℝ)*r^(d-1)) * (2*(d : ℝ)*(2*(k : ℝ)+1)^(d-1)) *
    (C / (r^(3/4 : ℝ)/2)^(d-1))^2 ≤ B₀ / r^(γ*((d : ℝ)-2)) at hnear
  apply (hs n x hx B hB k (variance d) (D/(k : ℝ)^(d-2)) hv.le (by positivity)
    (fun y z _ => latticeGreen_le_variance hd y z) (hf k hkp)).trans
  push_cast
  change (2*(d : ℝ)*r^(d-1)) * (2*(d : ℝ)*(2*(k : ℝ)+1)^(d-1)) *
    ((C / (r^(3/4 : ℝ)/2)^(d-1))^2*variance d) + D/(k : ℝ)^(d-2) ≤ _
  rw [← mul_assoc, add_div, mul_div_right_comm B₀ (variance d)]
  exact add_le_add (mul_le_mul_of_nonneg_right hnear hv.le) hfar

/-- The torus variance estimate at the same cutoff. The logarithmic
factor in the far Green bound is absorbed into half the decay exponent. -/
theorem torus_boundary_variance_rate_eventually (hd : 3 ≤ d) :
    ∃ A > 0, ∀ᶠ n : ℕ+ in atTop, ∀ (x : Torus d n), interior x →
      ∀ B : Finset (Torus d n),
        (B : Set (Torus d n)) = exteriorBoundary (torusInnerBox d n) →
        (∑ y ∈ B, ∑ z ∈ B, exitWeight (torusInnerBox d n) x y *
          exitWeight (torusInnerBox d n) x z * torusGreen y z) ≤
          A / ((n : ℕ) : ℝ)^(boundaryCutoffExponent d*((d : ℝ)-2)/2) := by
  obtain ⟨C, hC, hs⟩ := torus_boundary_variance_of_green hd
  obtain ⟨D, E, hD, hE, hf⟩ := torusGreen_far_eventually hd
  obtain ⟨F, hF, hdiag⟩ := diagonalRate_of_green lemma_2_4 lemma_2_6 lemma_2_7 d hd
  let B₀ := (2*(d : ℝ))^2 * 5^(d-1) * (C*2^(d-1))^2
  let K := variance d + F
  let γ := boundaryCutoffExponent d
  let η := γ*((d : ℝ)-2)/2
  let p := 3*(d : ℝ)/2
  have hd2 : (0 : ℝ) < (d : ℝ)-2 := by
    have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hγ := boundaryCutoffExponent_bounds hd
  have hη : 0 < η := by exact div_pos (mul_pos hγ.1 hd2) (by norm_num)
  have hη' : η ≤ (d : ℝ)-2 := by
    dsimp [η, γ]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hγ.2.le) hd2.le, hd2]
  have hK : 0 < K := add_pos (variance_pos hd) hF
  have hl₀ : ∀ᶠ r : ℝ in atTop, ‖Real.log r ^ p‖ ≤ 1 * ‖r^η‖ :=
    (isLittleO_log_rpow_rpow_atTop p hη).bound (by norm_num)
  have hl := tendsto_side.eventually hl₀
  refine ⟨B₀*K + D + E, by dsimp [B₀]; positivity, ?_⟩
  filter_upwards [hf, hdiag, hl,
    (Real.tendsto_log_atTop.comp tendsto_side).eventually (eventually_ge_atTop 0)]
    with n hfn hdn hln hlog
  let r := ((n : ℕ) : ℝ)
  let k := ⌈r^γ⌉₊
  have hr : 1 ≤ r := by dsimp [r]; exact_mod_cast n.pos
  have hrp : 0 < r := zero_lt_one.trans_le hr
  have hlog' : 0 ≤ Real.log r ^ p := Real.rpow_nonneg hlog _
  have hlogBound : Real.log r ^ p ≤ r^η := by
    change ‖Real.log r ^ p‖ ≤ 1 * ‖r^η‖ at hln
    simpa only [Function.comp_apply, Real.norm_of_nonneg hlog',
      Real.norm_of_nonneg (Real.rpow_nonneg hrp.le η), one_mul] using hln
  have hpow : r^(d-2 : ℕ) = r^((d : ℝ)-2) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega)]
    norm_num
  have hηpow : r^η ≤ r^(d-2 : ℕ) := by
    rw [hpow]
    exact Real.rpow_le_rpow_of_exponent_le hr hη'
  have hnearGreen (y z : Torus d n) : torusGreen y z ≤ K := by
    apply (torusGreen_le_diagonal hd y z).trans
    have hdn' : |torusGreen (0 : Torus d n) 0 - variance d| ≤ F * Real.log r^p / r^(d-2 : ℕ) := hdn
    have hh := (abs_le.mp hdn').2
    have hbound : F * Real.log r^p / r^(d-2 : ℕ) ≤ F :=
      (div_le_iff₀ (pow_pos hrp _)).mpr
        (mul_le_mul_of_nonneg_left (hlogBound.trans hηpow) hF.le)
    dsimp [K]
    linarith only [hh, hbound]
  have hk : r^γ ≤ (k : ℝ) := Nat.le_ceil _
  have hkp : 0 < k := by exact_mod_cast (show (0 : ℝ) < k from (Real.rpow_pos_of_pos hrp _).trans_le hk)
  have hkpow : r^(2*η) ≤ (k : ℝ)^(d-2) := by
    have he : (r^γ)^(d-2) = r^(2*η) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hrp.le, Nat.cast_sub (by omega)]
      congr 1
      dsimp [η]
      ring
    rw [← he]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hrp.le _) hk _
  have hfar : D * Real.log r^p / (k : ℝ)^(d-2) + E/r^(d-2 : ℕ) ≤ (D+E)/r^η := by
    rw [add_div]
    apply add_le_add
    · calc
        _ ≤ D*r^η / r^(2*η) := by
          apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlogBound hD.le)
            (Real.rpow_pos_of_pos hrp _) hkpow
        _ = _ := by rw [show 2*η = η+η by ring, Real.rpow_add hrp]; field_simp
    · exact div_le_div_of_nonneg_left hE.le (Real.rpow_pos_of_pos hrp _) hηpow
  have hnear := boundary_near_factor hd hr hC.le
  change (2*(d : ℝ)*r^(d-1)) * (2*(d : ℝ)*(2*(k : ℝ)+1)^(d-1)) *
    (C / (r^(3/4 : ℝ)/2)^(d-1))^2 ≤ B₀ / r^(γ*((d : ℝ)-2)) at hnear
  have hnear' := hnear.trans (div_le_div_of_nonneg_left (show 0 ≤ B₀ by dsimp [B₀]; positivity)
    (Real.rpow_pos_of_pos hrp _) (Real.rpow_le_rpow_of_exponent_le hr
      (show η ≤ γ*((d : ℝ)-2) by dsimp [η] at *; linarith only [hη])))
  intro x hx B hB
  apply (hs n x hx B hB k K (D * Real.log r^p/(k : ℝ)^(d-2)+E/r^(d-2 : ℕ))
    hK.le (by positivity) (fun y z _ => hnearGreen y z) (hfn k hkp)).trans
  push_cast
  change (2*(d : ℝ)*r^(d-1)) * (2*(d : ℝ)*(2*(k : ℝ)+1)^(d-1)) *
    ((C / (r^(3/4 : ℝ)/2)^(d-1))^2*K) + _ ≤ (B₀*K+D+E)/r^η
  rw [← mul_assoc, show B₀*K+D+E = B₀*K+(D+E) by ring, add_div, mul_div_right_comm B₀ K]
  exact add_le_add (mul_le_mul_of_nonneg_right hnear' hK.le) hfar

/-- The finitely many small side lengths can be absorbed into the constant
using the torus diagonal bound and total exit mass at most one. -/
theorem torus_boundary_variance_rate (hd : 3 ≤ d) :
    ∃ A > 0, ∀ (n : ℕ+) (x : Torus d n), interior x →
      ∀ B : Finset (Torus d n),
        (B : Set (Torus d n)) = exteriorBoundary (torusInnerBox d n) →
        (∑ y ∈ B, ∑ z ∈ B, exitWeight (torusInnerBox d n) x y *
          exitWeight (torusInnerBox d n) x z * torusGreen y z) ≤
          A / ((n : ℕ) : ℝ)^(boundaryCutoffExponent d*((d : ℝ)-2)/2) := by
  obtain ⟨A, hA, h⟩ := torus_boundary_variance_rate_eventually hd
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let η := boundaryCutoffExponent d*((d : ℝ)-2)/2
  let size (m : ℕ) : ℕ+ := ⟨m+1, by omega⟩
  let term (m : ℕ) := |torusGreen (0 : Torus d (size m)) 0| * ((m : ℝ)+1)^η
  have hnon (m) : 0 ≤ term m := by dsimp [term]; positivity
  let T := ∑ m ∈ Finset.range (N : ℕ), term m
  have hT : 0 ≤ T := Finset.sum_nonneg fun m _ => hnon m
  refine ⟨A+T, by positivity, fun n x hx B hB => ?_⟩
  let r := ((n : ℕ) : ℝ)
  have hr : 0 < r := by dsimp [r]; exact_mod_cast n.pos
  by_cases hn : N ≤ n
  · exact (hN n hn x hx B hB).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hT)
      (Real.rpow_pos_of_pos hr η).le)
  · let w := exitWeight (torusInnerBox d n) x
    let M := |torusGreen (0 : Torus d n) 0|
    have hw (y) : 0 ≤ w y := exitWeight_nonneg _ _ _
    have hs : ∑ y ∈ B, w y ≤ 1 :=
      sum_exitWeight_le_one (by omega) _ (interior_mem_innerBox hx) B hB
    have hvar : (∑ y ∈ B, ∑ z ∈ B, w y * w z * torusGreen y z) ≤ M := by
      calc
        _ ≤ ∑ y ∈ B, ∑ z ∈ B, w y * w z * M := by
          apply Finset.sum_le_sum
          intro y _
          apply Finset.sum_le_sum
          intro z _
          exact mul_le_mul_of_nonneg_left ((torusGreen_le_diagonal hd y z).trans (le_abs_self _))
            (mul_nonneg (hw y) (hw z))
        _ = ((∑ y ∈ B, w y)^2)*M := by simp [← sum_mul, ← mul_sum, mul_assoc, pow_two]
        _ ≤ M := by
          have hp := pow_le_pow_left₀ (Finset.sum_nonneg fun y _ => hw y) hs 2
          simpa using mul_le_mul_of_nonneg_right hp (abs_nonneg _)
    have hi : (n : ℕ)-1 ∈ Finset.range (N : ℕ) := by
      have hlt : (n : ℕ) < (N : ℕ) := lt_of_not_ge hn
      simp only [Finset.mem_range]
      omega
    have hsize : size ((n : ℕ)-1) = n := by
      apply Subtype.ext
      change (n : ℕ)-1+1 = (n : ℕ)
      exact Nat.sub_add_cancel n.pos
    have he : term ((n : ℕ)-1) = M*r^η := by
      dsimp only [term, M, r]
      have hp : ((↑((n : ℕ)-1) : ℝ)+1) = (n : ℕ) := by
        rw [Nat.cast_sub n.pos]
        norm_num
      rw [hp]
      exact congrArg (fun m : ℕ+ => |torusGreen (0 : Torus d m) 0| * ((n : ℕ) : ℝ)^η) hsize
    have hm : M*r^η ≤ T := he ▸ Finset.single_le_sum (fun i _ => hnon i) hi
    apply hvar.trans
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hr η)).mpr
      (hm.trans (le_add_of_nonneg_left hA.le))

/-- Lemma 2.8 with the paper's coupling and the variance bounds proved. -/
theorem lemma_2_8 : Lemma28 := by
  apply lemma_2_8_of_boundary_variance
  intro d hd
  obtain ⟨A, hA, hT⟩ := torus_boundary_variance_rate hd
  obtain ⟨B, hB, hZ⟩ := lattice_boundary_variance_rate hd
  let η := boundaryCutoffExponent d*((d : ℝ)-2)/2
  have hη : 0 < η := by
    have hd2 : (0 : ℝ) < (d : ℝ)-2 := by
      have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    exact div_pos (mul_pos (boundaryCutoffExponent_bounds hd).1 hd2) (by norm_num)
  refine ⟨A+B, η, by positivity, hη, fun n x hx BT BZ hBT hBZ => ?_⟩
  have hr : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  have hrp := zero_lt_one.trans_le hr
  exact ⟨(hT n x hx BT hBT).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hB.le)
      (Real.rpow_pos_of_pos hrp η).le),
    (hZ n x hx BZ hBZ).trans ((div_le_div_of_nonneg_left hB.le (Real.rpow_pos_of_pos hrp η)
      (Real.rpow_le_rpow_of_exponent_le hr (show η ≤ boundaryCutoffExponent d*((d : ℝ)-2) by
        dsimp [η] at *; linarith only [hη]))).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hA.le) (Real.rpow_pos_of_pos hrp η).le))⟩

end ZeroAverageGFF
