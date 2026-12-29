module
public import ZeroAverageGFF.LazyLattice
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Fourier inversion for the lazy lattice walk -/

@[expose] public section
noncomputable section

open Finset MeasureTheory Set

namespace ZeroAverageGFF
variable {d : ℕ}

/-- The Fourier cube uses a half-open interval in each coordinate. -/
def latticeFourierCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi univ (fun _ => Ioc (-Real.pi) Real.pi)

private theorem integrableOn_latticeFourierCube {E : Type*} [NormedAddCommGroup E]
    {f : (Fin d → ℝ) → E} (hf : Continuous f) :
    IntegrableOn f (latticeFourierCube d) := by
  apply (hf.continuousOn.integrableOn_compact (isCompact_pi_infinite (fun _ : Fin d => isCompact_Icc (a := -Real.pi) (b := Real.pi)))).mono_set
  intro θ hθ i
  have h := hθ i (mem_univ i)
  exact ⟨h.1.le, h.2⟩

private theorem integral_lattice_character_coord (m : ℤ) :
    (∫ t in Ioc (-Real.pi) Real.pi, Complex.exp (((m : ℂ)*Complex.I)*(t : ℂ))) =
      if m = 0 then ((2*Real.pi : ℝ) : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hm : m = 0
  · simp [hm]
    ring
  · rw [ite_eq_right hm, integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero)]
    have h : Complex.exp ((m : ℂ) * Complex.I * (Real.pi : ℂ)) =
        Complex.exp ((m : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      exact ⟨m, by push_cast; ring⟩
    rw [h, sub_self, zero_div]

private theorem integral_lattice_character_complex (z : Lattice d) :
    (∫ θ in latticeFourierCube d, Complex.exp ((∑ i, (θ i : ℂ)*(z i : ℂ))*Complex.I)) =
      if z = 0 then ((2*Real.pi : ℝ) : ℂ)^d else 0 := by
  classical
  let c (θ : Fin d → ℝ) := Complex.exp ((∑ i, (θ i : ℂ)*(z i : ℂ))*Complex.I)
  change (∫ θ in latticeFourierCube d, c θ) = _
  have hprod : (∫ θ in latticeFourierCube d, c θ) =
      ∏ i : Fin d, (if z i = 0 then ((2*Real.pi : ℝ) : ℂ) else 0) := by
    unfold latticeFourierCube
    rw [volume_pi, Measure.restrict_pi_pi]
    have he (θ : Fin d → ℝ) :
        c θ = ∏ i, Complex.exp (((z i : ℂ)*Complex.I)*(θ i : ℂ)) := by
      unfold c
      rw [← Complex.exp_sum, sum_mul]
      congr 1
      exact sum_congr rfl (fun i _ => by ring)
    simp_rw [he]
    rw [integral_fintype_prod_eq_prod (fun i (t : ℝ) => Complex.exp (((z i : ℂ)*Complex.I)*(t : ℂ)))]
    exact prod_congr rfl fun i _ => integral_lattice_character_coord (z i)
  rw [hprod]
  by_cases hz : z = 0
  · subst z
    simp only [Pi.zero_apply, ite_true, prod_const, card_univ, Fintype.card_fin]
  · obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! hn
      exact hz (funext hn)
    rw [ite_eq_right hz, prod_eq_zero (mem_univ i) (ite_eq_right hi)]

private theorem integral_lattice_character (z : Lattice d) :
    (∫ θ in latticeFourierCube d, Real.cos (∑ i, θ i * (z i : ℝ))) =
      if z = 0 then (2*Real.pi)^d else 0 := by
  classical
  let c (θ : Fin d → ℝ) := Complex.exp ((∑ i, (θ i : ℂ) * (z i : ℂ)) * Complex.I)
  have hci : IntegrableOn c (latticeFourierCube d) :=
    integrableOn_latticeFourierCube (by unfold c; fun_prop)
  have hre (θ : Fin d → ℝ) : (c θ).re = Real.cos (∑ i, θ i * (z i : ℝ)) := by
    have h : (∑ i, (θ i : ℂ) * (z i : ℂ)) = ((∑ i, θ i * (z i : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [show c θ = _ from congrArg Complex.exp (congrArg (· * Complex.I) h)]
    simp only [Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      mul_one, add_zero, Real.exp_zero, one_mul]
  simp_rw [← hre]
  rw [show (∫ θ in latticeFourierCube d, (c θ).re) =
      (∫ θ in latticeFourierCube d, c θ).re from integral_re hci]
  change (∫ θ in latticeFourierCube d, Complex.exp ((∑ i, (θ i : ℂ)*(z i : ℂ))*Complex.I)).re = _
  rw [integral_lattice_character_complex z]
  split <;> simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_re]

private theorem lazyLatticeStep_integral_cube (e : ℝ) {F : (Fin d → ℝ) → Lattice d → ℝ}
    (hF : ∀ z, Continuous (fun θ => F θ z)) (x : Lattice d) :
    lazyLatticeStep e (fun z => ∫ θ in latticeFourierCube d, F θ z) x =
      ∫ θ in latticeFourierCube d, lazyLatticeStep e (F θ) x := by
  let μ := volume.restrict (latticeFourierCube d)
  have hi (z : Lattice d) : Integrable (fun θ => F θ z) μ := integrableOn_latticeFourierCube (hF z)
  have hs (i : Fin d) : Integrable (fun θ =>
      F θ (x+Pi.single i 1) + F θ (x-Pi.single i 1)) μ := (hi _).add (hi _)
  have hsum : Integrable (fun θ => ∑ i, (F θ (x+Pi.single i 1) + F θ (x-Pi.single i 1))) μ :=
    integrable_finsetSum _ (fun i _ => hs i)
  unfold lazyLatticeStep step
  change _ = ∫ θ, e * F θ x + (1-e) *
    ((∑ i, (F θ (x+Pi.single i 1) + F θ (x-Pi.single i 1))) / (2*d)) ∂μ
  rw [integral_add ((hi _).const_mul _) ((hsum.div_const _).const_mul _),
    integral_const_mul, integral_const_mul, integral_div, integral_finsetSum _ (fun i _ => hs i)]
  simp_rw [integral_add (hi _) (hi _)]
  rfl

private theorem lazyLatticeStep_mul_cos_sub (e a : ℝ) (θ : Fin d → ℝ) (x y : Lattice d) :
    lazyLatticeStep e (fun z => a * Real.cos (∑ i, θ i * (((z-y) i : ℤ) : ℝ))) x =
      a * (lazyLatticeCharacteristic e θ * Real.cos (∑ i, θ i * (((x-y) i : ℤ) : ℝ))) := by
  rw [← lazyLatticeStep_cos e θ (x-y)]
  simp only [lazyLatticeStep, step, add_sub_right_comm, sub_right_comm,
    ← mul_add, ← mul_sum, mul_div_assoc]
  ring

/-- Fourier inversion on the cube of side length `2π`. -/
theorem lazyLatticeTransition_fourier (e : ℝ) (n : ℕ) (x y : Lattice d) :
    lazyLatticeTransition e n x y =
      (2*Real.pi)⁻¹^d * (∫ θ in latticeFourierCube d,
        lazyLatticeCharacteristic e θ ^ n * Real.cos (∑ i, θ i * (((x-y) i : ℤ) : ℝ))) := by
  let C := (2*Real.pi)⁻¹^d
  have hC : C * (2*Real.pi)^d = 1 := by
    dsimp [C]
    rw [← mul_pow, inv_mul_cancel₀ (by positivity : (2*Real.pi) ≠ 0), one_pow]
  have hcont : Continuous (lazyLatticeCharacteristic (d := d) e) := by
    unfold lazyLatticeCharacteristic
    fun_prop
  induction n generalizing x with
  | zero =>
    change (if x = y then (1 : ℝ) else 0) = _
    simp only [pow_zero, one_mul, integral_lattice_character, sub_eq_zero]
    split
    · exact hC.symm
    · rw [mul_zero]
  | succ n ih =>
    rw [lazyLatticeTransition_succ]
    simp_rw [ih, ← integral_const_mul]
    rw [lazyLatticeStep_integral_cube e (fun z => by fun_prop)]
    apply setIntegral_congr_fun
    · exact MeasurableSet.pi (to_countable _) (fun _ _ => measurableSet_Ioc)
    · intro θ _
      dsimp only
      rw [show (fun z : Lattice d => C *
        (lazyLatticeCharacteristic e θ ^ n * Real.cos (∑ i, θ i * (((z-y) i : ℤ) : ℝ)))) =
        (fun z : Lattice d => (C * lazyLatticeCharacteristic e θ ^ n) *
          Real.cos (∑ i, θ i * (((z-y) i : ℤ) : ℝ))) from
          funext fun _ => (mul_assoc _ _ _).symm, lazyLatticeStep_mul_cos_sub, pow_succ]
      ring


/-- The isotropic quadratic term and fourth-order remainder of the
characteristic function. -/
theorem lazyLatticeCharacteristic_quadratic {e : ℝ} (he : e ≤ 1) (hd : 0 < d)
    (θ : Fin d → ℝ) :
    let q := ∑ i, θ i ^ 2
    let a := (1-e)/(2*d)
    0 ≤ lazyLatticeCharacteristic e θ - (1-a*q) ∧
      lazyLatticeCharacteristic e θ - (1-a*q) ≤ (a/12) * q^2 := by
  let q := ∑ i, θ i ^ 2
  let a := (1-e)/(2*d)
  let s := ∑ i : Fin d, (Real.cos (θ i) - (1-θ i^2/2))
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr he) (by positivity)
  have h0 : 0 ≤ s := sum_nonneg fun i _ => sub_nonneg.mpr Real.one_sub_sq_div_two_le_cos
  have h1 : s ≤ q^2/24 := by
    have hsum : (∑ i : Fin d, θ i^4) ≤ q^2 := by
      calc
        _ ≤ ∑ i : Fin d, θ i^2 * q := by
          apply sum_le_sum
          intro i hi
          rw [show θ i^4 = θ i^2 * θ i^2 by ring]
          exact mul_le_mul_of_nonneg_left
            (single_le_sum (f := fun j => θ j^2) (fun j _ => sq_nonneg (θ j)) hi) (sq_nonneg _)
        _ = _ := by rw [← sum_mul, sq]
    calc
      _ ≤ ∑ i : Fin d, θ i^4 / 24 := sum_le_sum fun i _ => by
        linarith only [Real.cos_le_one_sub_sq_div_two_add_pow_four (θ i)]
      _ ≤ _ := by rw [← sum_div]; exact div_le_div_of_nonneg_right hsum (by norm_num)
  have heq : lazyLatticeCharacteristic e θ - (1-a*q) = (2*a)*s := by
    simp only [lazyLatticeCharacteristic, s, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← sum_div]
    dsimp [a, q]
    field_simp
    ring
  change 0 ≤ lazyLatticeCharacteristic e θ - (1-a*q) ∧
    lazyLatticeCharacteristic e θ - (1-a*q) ≤ (a/12)*q^2
  rw [heq]
  exact ⟨mul_nonneg (by positivity) h0,
    (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)⟩

/-- The characteristic function has Gaussian decay near zero. -/
theorem lazyLatticeCharacteristic_le_exp {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hd : 0 < d) (θ : Fin d → ℝ) (hθ : (∑ i, θ i^2) ≤ 1) :
    0 ≤ lazyLatticeCharacteristic e θ ∧
      lazyLatticeCharacteristic e θ ≤
        Real.exp (-((1-e)/(4*d)) * ∑ i, θ i^2) := by
  let q := ∑ i, θ i^2
  let a := (1-e)/(2*d)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 ≤ q := sum_nonneg fun i _ => sq_nonneg (θ i)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr he') (by positivity)
  have ha' : a ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨hl, hu⟩ := lazyLatticeCharacteristic_quadratic he' hd θ
  change 0 ≤ lazyLatticeCharacteristic e θ - (1-a*q) at hl
  change lazyLatticeCharacteristic e θ - (1-a*q) ≤ (a/12)*q^2 at hu
  have hθ' : q ≤ 1 := hθ
  constructor
  · linarith only [hl, mul_le_of_le_one_right ha hθ', ha']
  · have hbound : (a/12)*q^2 ≤ a*q/2 := by
      have hh := mul_le_mul_of_nonneg_left hθ' (mul_nonneg ha hq)
      nlinarith only [hh, mul_nonneg ha hq]
    have heq : -((1-e)/(4*d)) * q = -(a*q/2) := by dsimp [a]; ring
    change _ ≤ Real.exp (-((1-e)/(4*d)) * q)
    rw [heq]
    exact (show _ ≤ 1 + -(a*q/2) by linarith only [hu, hbound]).trans
      (by simpa only [add_comm] using Real.add_one_le_exp (-(a*q/2)))


/-- A uniform spectral bound on the part of the Fourier cube separated
from the origin. -/
theorem lazyLatticeCharacteristic_uniform_away_zero {e δ : ℝ} (he : 0 < e) (he' : e < 1)
    (hd : 0 < d) (hδ : 0 < δ) :
    ∃ q ∈ Ico (0 : ℝ) 1, ∀ θ : Fin d → ℝ, (∀ i, |θ i| ≤ Real.pi) →
      δ ≤ (∑ i, θ i^2) → |lazyLatticeCharacteristic e θ| ≤ q := by
  let K := (Set.pi univ (fun _ : Fin d => Icc (-Real.pi) Real.pi)) ∩
    (fun θ : Fin d → ℝ => ∑ i, θ i^2) ⁻¹' Ici δ
  have hK : IsCompact K := by
    apply (isCompact_univ_pi (fun _ : Fin d => isCompact_Icc (a := -Real.pi) (b := Real.pi))).inter_right
    exact isClosed_Ici.preimage (by fun_prop)
  have hcont : Continuous (fun θ : Fin d → ℝ => |lazyLatticeCharacteristic e θ|) := by
    unfold lazyLatticeCharacteristic
    fun_prop
  by_cases hne : K.Nonempty
  · obtain ⟨θ, hθ, hmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
    have hnz : θ ≠ 0 := by
      rintro rfl
      have hc : δ ≤ ∑ i : Fin d, (0 : ℝ)^2 := hθ.2
      simp at hc
      linarith
    refine ⟨|lazyLatticeCharacteristic e θ|, ⟨abs_nonneg _,
      abs_lazyLatticeCharacteristic_lt_one he he' hd hnz (fun i => abs_le.mpr (hθ.1 i (mem_univ i)))⟩,
      ?_⟩
    intro u hu hδu
    exact hmax (show u ∈ K from ⟨fun i _ => abs_le.mp (hu i), hδu⟩)
  · refine ⟨0, ⟨le_rfl, zero_lt_one⟩, ?_⟩
    intro u hu hδu
    exact (hne ⟨u, ⟨fun i _ => abs_le.mp (hu i), hδu⟩⟩).elim


/-- Pointwise Fourier multiplier error in the unit ball. The fourth-order
single-step error is multiplied by the decaying powers of the two kernels. -/
theorem lazyLatticeCharacteristic_pow_gaussian_error {e : ℝ}
    (he : 0 ≤ e) (he' : e ≤ 1) (hd : 0 < d) (n : ℕ) (θ : Fin d → ℝ)
    (hθ : (∑ i, θ i^2) ≤ 1) :
    let q := ∑ i, θ i^2
    let a := (1-e)/(2*d)
    |lazyLatticeCharacteristic e θ ^ n - Real.exp (-(a*q*(n : ℝ)))| ≤
      ((a/12+a^2)*q^2) * n * Real.exp (-(a*q*((n-1 : ℕ) : ℝ)/2)) := by
  let q := ∑ i, θ i^2
  let a := (1-e)/(2*d)
  let φ := lazyLatticeCharacteristic e θ
  let g := Real.exp (-(a*q))
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 ≤ q := sum_nonneg fun i _ => sq_nonneg (θ i)
  have hq' : q ≤ 1 := hθ
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr he') (by positivity)
  have ha' : a ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have haq : 0 ≤ a*q := mul_nonneg ha hq
  have haq' : a*q ≤ 1 := (mul_le_of_le_one_right ha hq').trans (by linarith)
  have hφ : 0 ≤ φ ∧ φ ≤ Real.exp (-(a*q)/2) := by
    convert lazyLatticeCharacteristic_le_exp he he' hd θ hθ using 2
    congr 1
    dsimp [a, q]
    ring
  have hg : g ≤ Real.exp (-(a*q)/2) := Real.exp_le_exp.mpr (by linarith)
  obtain ⟨hl, hu⟩ := lazyLatticeCharacteristic_quadratic he' hd θ
  change 0 ≤ φ-(1-a*q) at hl
  change φ-(1-a*q) ≤ (a/12)*q^2 at hu
  have hgerr : |g - (1-a*q)| ≤ (a*q)^2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := -(a*q)) (by rwa [abs_neg, abs_of_nonneg haq])
    dsimp [g]
    rw [show Real.exp (-(a*q)) - (1-a*q) = Real.exp (-(a*q))-1-(-(a*q)) by ring,
      show (a*q)^2 = (-(a*q))^2 by ring]
    exact h
  have herr : |φ-g| ≤ (a/12+a^2)*q^2 := by
    calc
      _ = |(φ-(1-a*q)) - (g-(1-a*q))| := by congr 1; ring
      _ ≤ |φ-(1-a*q)| + |g-(1-a*q)| := abs_sub _ _
      _ ≤ (a/12)*q^2 + (a*q)^2 := add_le_add (by rwa [abs_of_nonneg hl]) hgerr
      _ = _ := by ring
  have hm : max |φ| |g| ≤ Real.exp (-(a*q)/2) := by
    rw [abs_of_nonneg hφ.1, abs_of_nonneg (Real.exp_pos _).le]
    exact max_le hφ.2 hg
  have hgn : g^n = Real.exp (-(a*q*(n : ℝ))) := by
    dsimp [g]
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  change |φ^n - _| ≤ _
  rw [← hgn]
  calc
    _ ≤ |φ-g| * n * max |φ| |g| ^ (n-1) := abs_pow_sub_pow_le φ g n
    _ ≤ (((a/12+a^2)*q^2)*n) * Real.exp (-(a*q)/2) ^ (n-1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right herr (Nat.cast_nonneg _))
        (pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _)) hm _)
        (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.exp_natCast_mul]
      congr 2
      ring


/-- Fourier transform of the isotropic Gaussian, with the same phase
convention as the lattice transition formula. -/
theorem lattice_gaussian_fourier_integral {a : ℝ} (ha : 0 < a) (z : Fin d → ℝ) :
    (∫ θ : Fin d → ℝ, Real.exp (-a * ∑ i, θ i^2) * Real.cos (∑ i, θ i*z i)) =
      (Real.pi/a)^((d : ℝ)/2) * Real.exp (-(∑ i, z i^2)/(4*a)) := by
  let c (i : Fin d) : ℂ := (z i : ℂ) * Complex.I
  let F (θ : Fin d → ℝ) := Complex.exp
    (-(a : ℂ) * (∑ i, (θ i : ℂ)^2) + ∑ i, c i * (θ i : ℂ))
  have ha' : 0 < (a : ℂ).re := ha
  have hF : Integrable F := GaussianFourier.integrable_cexp_neg_mul_sum_add ha' c
  have hRe (θ : Fin d → ℝ) :
      (F θ).re = Real.exp (-a * ∑ i, θ i^2) * Real.cos (∑ i, θ i*z i) := by
    have hx : (∑ i, (θ i : ℂ)^2) = ((∑ i, θ i^2 : ℝ) : ℂ) := by push_cast; rfl
    have hy : (∑ i, c i * (θ i : ℂ)) = ((∑ i, θ i*z i : ℝ) : ℂ) * Complex.I := by
      push_cast
      rw [sum_mul]
      exact sum_congr rfl (fun i _ => by dsimp [c]; ring)
    simp only [F, hx, hy, Complex.exp_re, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, neg_zero, zero_add]
  simp_rw [← hRe]
  rw [show (∫ θ, (F θ).re) = (∫ θ, F θ).re from integral_re hF]
  have hi := GaussianFourier.integral_cexp_neg_mul_sum_add ha' c
  change (∫ θ, F θ) = _ at hi
  rw [hi, Fintype.card_fin]
  have hsum : (∑ i, c i^2) = ((-(∑ i, z i^2) : ℝ) : ℂ) := by
    push_cast
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by dsimp [c]; rw [mul_pow, Complex.I_sq]; ring
  have he : ((d : ℂ)/2) = (((d : ℝ)/2 : ℝ) : ℂ) := by push_cast; rfl
  have hden : (4 : ℂ) * (a : ℂ) = ((4*a : ℝ) : ℂ) := by push_cast; rfl
  rw [hsum, he, hden, ← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_cpow (by positivity),
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]


private theorem integrable_lattice_gaussian {a : ℝ} (ha : 0 < a) :
    Integrable (fun θ : Fin d → ℝ => Real.exp (-a * ∑ i, θ i^2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sum_add
    (show 0 < (a : ℂ).re from ha) (fun _ : Fin d => (0 : ℂ))
  have h' := h.re
  convert h' using 1
  ext θ
  have hx : (∑ i, (θ i : ℂ)^2) = ((∑ i, θ i^2 : ℝ) : ℂ) := by push_cast; rfl
  simp only [hx, zero_mul, sum_const_zero, add_zero, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_re, RCLike.re_to_complex]

private theorem sq_mul_exp_neg_le {q t : ℝ} (hq : 0 ≤ q) (ht : 0 < t) :
    q^2 * Real.exp (-(t*q)) ≤ (8/t^2) * Real.exp (-(t*q/2)) := by
  let u := t*q/2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have h := Real.pow_div_factorial_le_exp u hu 2
  norm_num at h
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-u)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h'
  have hq' : q^2 * Real.exp (-u) ≤ 8/t^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
    dsimp [u] at h' ⊢
    nlinarith only [h']
  calc
    _ = (q^2 * Real.exp (-u)) * Real.exp (-u) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [u]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hq' (Real.exp_pos _).le

/-- Integrating the local multiplier error gives the order needed for the
large-time part of the Green-function comparison. -/
theorem lazyLatticeCharacteristic_integral_near_error {e : ℝ}
    (he : 0 ≤ e) (he' : e < 1) (hd : 0 < d) (n : ℕ) (hn : 2 ≤ n) :
    let a := (1-e)/(2*d)
    let N := (n : ℝ)
    (∫ θ in {θ : Fin d → ℝ | (∑ i, θ i^2) ≤ 1},
      |lazyLatticeCharacteristic e θ ^ n - Real.exp (-(a*(∑ i, θ i^2)*N))|) ≤
      (a/12+a^2) * (128/a^2) * (8*Real.pi/a)^((d : ℝ)/2) *
        N^(-((d : ℝ)/2+1)) := by
  dsimp only
  let a := (1-e)/(2*d)
  let N := (n : ℝ)
  let q (θ : Fin d → ℝ) := ∑ i, θ i^2
  let K := {θ | q θ ≤ 1}
  let F (θ : Fin d → ℝ) :=
    |lazyLatticeCharacteristic e θ ^ n - Real.exp (-(a*q θ*N))|
  let t := a*N/4
  let M := (a/12+a^2)*N*(8/t^2)
  let G (θ : Fin d → ℝ) := M * Real.exp (-(t/2)*q θ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < n by omega)
  have ht : 0 < t := by dsimp [t]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hK : MeasurableSet K := isClosed_le (by unfold q; fun_prop) continuous_const |>.measurableSet
  have hG : Integrable G := (integrable_lattice_gaussian (show 0 < t/2 by positivity)).const_mul M
  have hFG (θ : Fin d → ℝ) (hθ : θ ∈ K) : F θ ≤ G θ := by
    have hq : 0 ≤ q θ := sum_nonneg fun i _ => sq_nonneg (θ i)
    have hn' : N/2 ≤ ((n-1 : ℕ) : ℝ) := by
      dsimp [N]
      rw [Nat.cast_sub (by omega)]
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      norm_num
      linarith
    have hexp : Real.exp (-(a*q θ*((n-1 : ℕ) : ℝ)/2)) ≤ Real.exp (-(t*q θ)) := by
      apply Real.exp_le_exp.mpr
      dsimp [t]
      nlinarith only [mul_le_mul_of_nonneg_left hn' (mul_nonneg ha.le hq)]
    calc
      _ ≤ ((a/12+a^2)*q θ^2)*N*Real.exp (-(a*q θ*((n-1 : ℕ) : ℝ)/2)) :=
        lazyLatticeCharacteristic_pow_gaussian_error he he'.le hd n θ hθ
      _ ≤ ((a/12+a^2)*q θ^2)*N*Real.exp (-(t*q θ)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = ((a/12+a^2)*N) * (q θ^2 * Real.exp (-(t*q θ))) := by ring
      _ ≤ _ := by
        simpa only [G, M, mul_assoc, neg_mul, show t*q θ/2 = (t/2)*q θ by ring] using
          mul_le_mul_of_nonneg_left (sq_mul_exp_neg_le hq ht)
            (show 0 ≤ (a/12+a^2)*N by positivity)
  have hF : IntegrableOn F K := by
    apply hG.integrableOn.mono'
    · apply Continuous.aestronglyMeasurable
      unfold F q lazyLatticeCharacteristic
      fun_prop
    · filter_upwards [ae_restrict_mem hK] with θ hθ
      rw [Real.norm_eq_abs, abs_abs]
      exact hFG θ hθ
  have hI : (∫ θ in K, F θ) ≤ ∫ θ, G θ :=
    (setIntegral_mono_on hF hG.integrableOn hK hFG).trans
      (setIntegral_le_integral hG (Filter.Eventually.of_forall fun θ =>
        mul_nonneg hM (Real.exp_pos _).le))
  have hgauss : (∫ θ : Fin d → ℝ, Real.exp (-(t/2)*q θ)) =
      (Real.pi/(t/2))^((d : ℝ)/2) := by
    simpa [q] using (lattice_gaussian_fourier_integral (show 0 < t/2 by positivity)
      (0 : Fin d → ℝ))
  change (∫ θ in K, F θ) ≤ _
  apply hI.trans_eq
  show (∫ θ, M * Real.exp (-(t/2)*q θ)) = _
  rw [integral_const_mul, hgauss]
  have hsplit : Real.pi/(t/2) = (8*Real.pi/a)*(1/N) := by dsimp [t]; field_simp [ha.ne', hN.ne']; ring
  have hM' : M = (a/12+a^2)*(128/a^2)*(1/N) := by dsimp [M, t]; field_simp [ha.ne', hN.ne']; ring
  rw [hsplit, hM', Real.mul_rpow (by positivity) (by positivity), one_div N,
    Real.inv_rpow hN.le, ← Real.rpow_neg hN.le]
  change _ = (a/12+a^2)*(128/a^2)*(8*Real.pi/a)^((d : ℝ)/2)*N^(-((d : ℝ)/2+1))
  rw [show -((d : ℝ)/2+1) = -(d : ℝ)/2 + (-1) by ring, Real.rpow_add hN, Real.rpow_neg_one]
  ring_nf


/-- The part of the lattice Fourier integral outside the unit ball is
exponentially small, uniformly in the spatial displacement. -/
theorem lazyLatticeCharacteristic_integral_far_bound {e : ℝ}
    (he : 0 < e) (he' : e < 1) (hd : 0 < d) :
    ∃ ρ ∈ Ico (0 : ℝ) 1, ∀ (n : ℕ) (z : Fin d → ℝ),
      |∫ θ in latticeFourierCube d \ {θ | (∑ i, θ i^2) ≤ 1},
        lazyLatticeCharacteristic e θ ^ n * Real.cos (∑ i, θ i*z i)| ≤
      (2*Real.pi)^d * ρ^n := by
  obtain ⟨ρ, hρ, hfar⟩ := lazyLatticeCharacteristic_uniform_away_zero he he' hd (δ := 1) one_pos
  refine ⟨ρ, hρ, ?_⟩
  intro n z
  let S := latticeFourierCube d \ {θ | (∑ i, θ i^2) ≤ 1}
  let f (θ : Fin d → ℝ) := lazyLatticeCharacteristic e θ ^ n * Real.cos (∑ i, θ i*z i)
  have hvol : volume (latticeFourierCube d) = ENNReal.ofReal ((2*Real.pi)^d) := by
    unfold latticeFourierCube
    rw [volume_pi, Measure.pi_pi]
    simp only [Real.volume_Ioc, sub_neg_eq_add, prod_const, card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity), two_mul]
  have hS : volume S ≤ volume (latticeFourierCube d) := measure_mono sdiff_subset
  have hfin : volume S ≠ ⊤ := (hS.trans_lt (hvol ▸ ENNReal.ofReal_lt_top)).ne
  have hf : IntegrableOn f S := by
    apply (integrableOn_latticeFourierCube (f := f) ?_).mono_set sdiff_subset
    unfold f lazyLatticeCharacteristic
    fun_prop
  have hpt (θ : Fin d → ℝ) (hθ : θ ∈ S) : |f θ| ≤ ρ^n := by
    have hb (i : Fin d) : |θ i| ≤ Real.pi :=
      abs_le.mpr ⟨(hθ.1 i (mem_univ i)).1.le, (hθ.1 i (mem_univ i)).2⟩
    have hq : 1 ≤ ∑ i, θ i^2 := (lt_of_not_ge hθ.2).le
    dsimp only [f]
    rw [abs_mul, abs_pow]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      (pow_le_pow_left₀ (abs_nonneg _) (hfar θ hb hq) _)
  have hbound : (∫ θ in S, |f θ|) ≤ ∫ θ in S, ρ^n := by
    have hm : MeasurableSet S := (MeasurableSet.pi (to_countable _) (fun _ _ => measurableSet_Ioc)).diff
      (isClosed_le (by fun_prop) continuous_const).measurableSet
    exact setIntegral_mono_on hf.abs (integrableOn_const hfin) hm hpt
  have hM : (volume S).toReal ≤ (2*Real.pi)^d := by
    rw [← ENNReal.toReal_ofReal (show 0 ≤ (2*Real.pi)^d by positivity)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hS.trans_eq hvol)
  change |∫ θ in S, f θ| ≤ _
  calc
    _ ≤ ∫ θ in S, |f θ| := by simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := volume.restrict S) (f := f))
    _ ≤ _ := hbound
    _ = (volume S).toReal * ρ^n := by rw [setIntegral_const, smul_eq_mul]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right hM (pow_nonneg hρ.1 _)

/-- The Gaussian Fourier tail outside the unit ball is exponentially small. -/
theorem lattice_gaussian_fourier_integral_far_bound {a : ℝ} (ha : 0 < a) (z : Fin d → ℝ) :
    |∫ θ in {θ : Fin d → ℝ | (∑ i, θ i^2) ≤ 1}ᶜ,
      Real.exp (-a * ∑ i, θ i^2) * Real.cos (∑ i, θ i*z i)| ≤
      Real.exp (-a/2) * (2*Real.pi/a)^((d : ℝ)/2) := by
  let q (θ : Fin d → ℝ) := ∑ i, θ i^2
  let S := {θ | q θ ≤ 1}ᶜ
  let f (θ : Fin d → ℝ) := Real.exp (-a*q θ) * Real.cos (∑ i, θ i*z i)
  let g (θ : Fin d → ℝ) := Real.exp (-a*q θ)
  let G (θ : Fin d → ℝ) := Real.exp (-a/2) * Real.exp (-(a/2)*q θ)
  have hg : Integrable g := integrable_lattice_gaussian ha
  have hf : Integrable f := by
    apply hg.mono' (by unfold f q; fun_prop)
    exact Filter.Eventually.of_forall fun θ => by
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hG : Integrable G := (integrable_lattice_gaussian (show 0 < a/2 by positivity)).const_mul _
  have hS : MeasurableSet S := (isClosed_le (by unfold q; fun_prop) continuous_const).measurableSet.compl
  have hpt (θ : Fin d → ℝ) (hθ : θ ∈ S) : |f θ| ≤ G θ := by
    have hq : 1 ≤ q θ := (lt_of_not_ge hθ).le
    dsimp only [f, G]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hq ha.le])
  change |∫ θ in S, f θ| ≤ _
  calc
    _ ≤ ∫ θ in S, |f θ| := by simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := volume.restrict S) (f := f))
    _ ≤ ∫ θ in S, G θ := setIntegral_mono_on hf.abs.integrableOn hG.integrableOn hS hpt
    _ ≤ ∫ θ, G θ := setIntegral_le_integral hG (Filter.Eventually.of_forall fun θ =>
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = _ := by
      unfold G
      rw [integral_const_mul]
      have h : (∫ θ : Fin d → ℝ, Real.exp (-(a/2)*q θ)) =
          (Real.pi/(a/2))^((d : ℝ)/2) := by
        simpa [q] using lattice_gaussian_fourier_integral (show 0 < a/2 by positivity)
          (0 : Fin d → ℝ)
      rw [h, show Real.pi/(a/2) = 2*Real.pi/a by ring]


/-- Uniform Fourier comparison with the lattice Gaussian, keeping the
large-frequency exponential remainders explicit. -/
theorem lazyLatticeTransition_gaussian_error {e : ℝ}
    (he : 0 < e) (he' : e < 1) (hd : 0 < d) :
    ∃ ρ ∈ Ico (0 : ℝ) 1, ∀ (n : ℕ), 2 ≤ n → ∀ x y : Lattice d,
      let a := (1-e)/(2*d)
      let N := (n : ℝ)
      let r := ∑ i, (((x-y) i : ℤ) : ℝ)^2
      |lazyLatticeTransition e n x y -
        (2*Real.pi)⁻¹^d * (Real.pi/(a*N))^((d : ℝ)/2) * Real.exp (-r/(4*(a*N)))| ≤
        (2*Real.pi)⁻¹^d *
          ((a/12+a^2) * (128/a^2) * (8*Real.pi/a)^((d : ℝ)/2) * N^(-((d : ℝ)/2+1)) +
            (2*Real.pi)^d*ρ^n + Real.exp (-(a*N)/2)*(2*Real.pi/(a*N))^((d : ℝ)/2)) := by
  obtain ⟨ρ, hρ, hfart⟩ := lazyLatticeCharacteristic_integral_far_bound he he' hd
  refine ⟨ρ, hρ, ?_⟩
  intro n hn x y
  dsimp only
  let a := (1-e)/(2*d)
  let N := (n : ℝ)
  let z (i : Fin d) := (((x-y) i : ℤ) : ℝ)
  let q (θ : Fin d → ℝ) := ∑ i, θ i^2
  let K := {θ | q θ ≤ 1}
  let φ := latticeFourierCube d
  let f (θ : Fin d → ℝ) := lazyLatticeCharacteristic e θ^n * Real.cos (∑ i, θ i*z i)
  let g (θ : Fin d → ℝ) := Real.exp (-(a*N)*q θ) * Real.cos (∑ i, θ i*z i)
  have ha : 0 < a := by dsimp [a]; positivity
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < n by omega)
  have hK : MeasurableSet K := (isClosed_le (by unfold q; fun_prop) continuous_const).measurableSet
  have hsub : K ⊆ φ := by
    intro θ hθ i _
    have hqi : θ i ^ 2 ≤ q θ := single_le_sum (f := fun i => θ i^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
    have hp : 1 < Real.pi := by linarith [Real.pi_gt_three]
    have habs := (sq_le_one_iff_abs_le_one (a := θ i)).mp (hqi.trans hθ)
    exact ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2.trans hp.le⟩
  have hf : IntegrableOn f φ := by
    apply integrableOn_latticeFourierCube
    unfold f lazyLatticeCharacteristic
    fun_prop
  have hg : Integrable g := by
    apply (integrable_lattice_gaussian (d := d) (mul_pos ha hN)).mono' (by unfold g q; fun_prop)
    exact Filter.Eventually.of_forall fun θ => by
      dsimp only [g, q]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hsplitf := setIntegral_sdiff hK hf hsub
  have hsplitg := integral_add_compl hK hg
  have ht : lazyLatticeTransition e n x y = (2*Real.pi)⁻¹^d * ∫ θ in φ, f θ :=
    lazyLatticeTransition_fourier e n x y
  have hgauss : (∫ θ, g θ) = (Real.pi/(a*N))^((d : ℝ)/2) *
      Real.exp (-(∑ i, z i^2)/(4*(a*N))) :=
    lattice_gaussian_fourier_integral (mul_pos ha hN) z
  have hnear : |(∫ θ in K, f θ) - ∫ θ in K, g θ| ≤
      (a/12+a^2) * (128/a^2) * (8*Real.pi/a)^((d : ℝ)/2) * N^(-((d : ℝ)/2+1)) := by
    rw [← integral_sub (hf.mono_set hsub) hg.integrableOn]
    apply (show |∫ θ in K, f θ - g θ| ≤ ∫ θ in K, |f θ - g θ| from
      by simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume.restrict K) (f := fun θ => f θ - g θ))).trans
    apply le_trans _ (lazyLatticeCharacteristic_integral_near_error he.le he' hd n hn)
    apply setIntegral_mono_on ((hf.mono_set hsub).sub hg.integrableOn).abs
    · apply (integrableOn_latticeFourierCube (f := fun θ => |lazyLatticeCharacteristic e θ^n -
        Real.exp (-(a*q θ*N))|) ?_).mono_set hsub
      unfold q lazyLatticeCharacteristic
      fun_prop
    · exact hK
    · intro θ _
      simp only [f, g, Pi.sub_apply]
      rw [← sub_mul, abs_mul, show -(a*N)*q θ = -(a*q θ*N) by ring]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hfarf : |∫ θ in φ \ K, f θ| ≤ (2*Real.pi)^d*ρ^n := hfart n z
  have hfarg : |∫ θ in Kᶜ, g θ| ≤ Real.exp (-(a*N)/2)*(2*Real.pi/(a*N))^((d : ℝ)/2) :=
    lattice_gaussian_fourier_integral_far_bound (mul_pos ha hN) z
  change |lazyLatticeTransition e n x y -
      ((2*Real.pi)⁻¹^d) * (Real.pi/(a*N))^((d : ℝ)/2) *
      Real.exp (-(∑ i, z i^2)/(4*(a*N)))| ≤ _
  rw [ht, mul_assoc, ← hgauss, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsplit : (∫ θ in φ, f θ) - ∫ θ, g θ =
      ((∫ θ in K, f θ) - ∫ θ in K, g θ) + (∫ θ in φ \ K, f θ) - ∫ θ in Kᶜ, g θ := by
    linarith only [hsplitf, hsplitg]
  rw [hsplit]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hnear hfarf)) hfarg)


private theorem exp_neg_mul_le_rpow {c p : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ t : ℝ, 1 ≤ t → Real.exp (-(c*t)) ≤ C*t^(-p) := by
  obtain ⟨k, hk⟩ := exists_nat_gt p
  let C := (k.factorial : ℝ)/c^k
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro t ht
  have ht' : 0 < t := by linarith
  have h := Real.pow_div_factorial_le_exp (c*t) (by positivity) k
  rw [Real.exp_neg]
  calc
    _ ≤ ((c*t)^k / (k.factorial : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) h
    _ = C * t ^ (-(k : ℝ)) := by
      rw [inv_div, Real.rpow_neg ht'.le, Real.rpow_natCast, mul_pow]
      dsimp [C]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) (by dsimp [C]; positivity)

/-- The uniform local central limit bound used for the large-time range
of the lattice Green expansion. -/
theorem lazyLatticeTransition_gaussian_error_rate {e : ℝ}
    (he : 0 < e) (he' : e < 1) (hd : 0 < d) :
    ∃ C > 0, ∀ (n : ℕ), 2 ≤ n → ∀ x y : Lattice d,
      let a := (1-e)/(2*d)
      let N := (n : ℝ)
      let r := ∑ i, (((x-y) i : ℤ) : ℝ)^2
      |lazyLatticeTransition e n x y -
        (2*Real.pi)⁻¹^d * (Real.pi/(a*N))^((d : ℝ)/2) * Real.exp (-r/(4*(a*N)))| ≤
        C * N^(-((d : ℝ)/2+1)) := by
  let a := (1-e)/(2*d)
  let b := (d : ℝ)/2
  let A := (a/12+a^2) * (128/a^2) * (8*Real.pi/a)^b
  let D := (2*Real.pi)^d
  let E := (2*Real.pi/a)^b
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨ρ, hρ, hmain⟩ := lazyLatticeTransition_gaussian_error he he' hd
  let u := max ρ (1/2)
  have hu : 0 < u := (by norm_num : (0 : ℝ) < 1/2).trans_le (le_max_right _ _)
  have hu' : u < 1 := max_lt hρ.2 (by norm_num)
  obtain ⟨B, hB, hBnd⟩ := exp_neg_mul_le_rpow (p := b+1) (neg_pos.mpr (Real.log_neg hu hu'))
  obtain ⟨F, hF, hFnd⟩ := exp_neg_mul_le_rpow (p := b+1) (show 0 < a/2 by positivity)
  refine ⟨(2*Real.pi)⁻¹^d * (A+D*B+E*F), by dsimp [D,E]; positivity, ?_⟩
  intro n hn x y
  dsimp only
  let N := (n : ℝ)
  have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ n by omega)
  have hρn : ρ^n ≤ B*N^(-(b+1)) := by
    apply (pow_le_pow_left₀ hρ.1 (show ρ ≤ u from le_max_left _ _) n).trans
    have h := hBnd N hN
    rw [show -(-Real.log u * N) = (n : ℝ) * Real.log u by dsimp [N]; ring,
      Real.exp_natCast_mul, Real.exp_log hu] at h
    exact h
  have hEn : Real.exp (-(a*N)/2) * (2*Real.pi/(a*N))^b ≤ E*F*N^(-(b+1)) := by
    have hex : Real.exp (-(a*N)/2) ≤ F*N^(-(b+1)) := by
      convert hFnd N hN using 1
      congr 2
      ring
    have hE' : (2*Real.pi/(a*N))^b ≤ E := by
      dsimp [E]
      have hab : a ≤ a*N := by nlinarith only [mul_le_mul_of_nonneg_left hN ha.le]
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left (by positivity) ha hab) (by dsimp [b]; positivity)
    exact (mul_le_mul hex hE' (by positivity) (by positivity)).trans_eq (by ring)
  apply (hmain n hn x y).trans
  change (2*Real.pi)⁻¹^d * (A*N^(-(b+1)) + D*ρ^n +
    Real.exp (-(a*N)/2)*(2*Real.pi/(a*N))^b) ≤
    (2*Real.pi)⁻¹^d * (A+D*B+E*F) * N^(-(b+1))
  rw [mul_assoc ((2*Real.pi)⁻¹^d)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ A*N^(-(b+1)) + D*(B*N^(-(b+1))) + E*F*N^(-(b+1)) :=
      add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hρn hD) _) hEn
    _ = _ := by ring


/-- Analytic continuation of the characteristic function to complex frequencies. -/
def lazyLatticeCharacteristicComplex (e : ℝ) (w : Fin d → ℂ) : ℂ :=
  e + (1-(e : ℂ)) * (∑ i, Complex.cosh (w i)) / d

private def lazyLatticeStepComplex (e : ℝ) (f : Lattice d → ℂ) (x : Lattice d) : ℂ :=
  e*f x + (1-(e : ℂ)) *
    (∑ i : Fin d, (f (x+Pi.single i 1) + f (x-Pi.single i 1))) / (2*d)

private theorem lazyLatticeStepComplex_ofReal (e : ℝ) (f : Lattice d → ℝ) (x : Lattice d) :
    (lazyLatticeStep e f x : ℂ) = lazyLatticeStepComplex e (fun z => (f z : ℂ)) x := by
  simp only [lazyLatticeStep, step, lazyLatticeStepComplex]
  push_cast
  ring

private theorem lazyLatticeStepComplex_exp (e : ℝ) (w : Fin d → ℂ) (a : ℂ)
    (x y : Lattice d) :
    lazyLatticeStepComplex e (fun z => a * Complex.exp (∑ i, w i * (((z-y) i : ℤ) : ℂ))) x =
      a * (lazyLatticeCharacteristicComplex e w * Complex.exp (∑ i, w i * (((x-y) i : ℤ) : ℂ))) := by
  classical
  let u := ∑ i, w i * (((x-y) i : ℤ) : ℂ)
  have hs (i : Fin d) :
      (∑ j : Fin d, w j * (((Pi.single i (1 : ℤ) : Lattice d) j : ℤ) : ℂ)) = w i := by
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have hplus (i : Fin d) :
      (∑ j, w j * (((x + Pi.single i 1 - y : Lattice d) j : ℤ) : ℂ)) = u+w i := by
    rw [add_sub_right_comm]
    simp only [Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib, hs, u]
  have hminus (i : Fin d) :
      (∑ j, w j * (((x - Pi.single i 1 - y : Lattice d) j : ℤ) : ℂ)) = u-w i := by
    rw [sub_right_comm]
    simp only [Pi.sub_apply, Int.cast_sub, mul_sub, sum_sub_distrib, hs, u]
  have hpair (i : Fin d) : a * Complex.exp (u+w i) + a * Complex.exp (u-w i) =
      (2*a*Complex.exp u) * Complex.cosh (w i) := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_add, Complex.cosh]
    ring
  simp only [lazyLatticeStepComplex, lazyLatticeCharacteristicComplex, hplus, hminus, hpair, ← mul_sum]
  change (e : ℂ) * (a*Complex.exp u) + _ = _
  by_cases hd : d = 0
  · subst d; simp [u]; ring
  · have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    field_simp
    ring

private theorem lazyLatticeStepComplex_integral_cube (e : ℝ)
    {F : (Fin d → ℝ) → Lattice d → ℂ}
    (hF : ∀ z, Continuous (fun θ => F θ z)) (x : Lattice d) :
    lazyLatticeStepComplex e (fun z => ∫ θ in latticeFourierCube d, F θ z) x =
      ∫ θ in latticeFourierCube d, lazyLatticeStepComplex e (F θ) x := by
  let μ := volume.restrict (latticeFourierCube d)
  have hi (z : Lattice d) : Integrable (fun θ => F θ z) μ := integrableOn_latticeFourierCube (hF z)
  have hs (i : Fin d) : Integrable (fun θ =>
      F θ (x+Pi.single i 1) + F θ (x-Pi.single i 1)) μ := (hi _).add (hi _)
  have hsum : Integrable (fun θ => ∑ i, (F θ (x+Pi.single i 1) + F θ (x-Pi.single i 1))) μ :=
    integrable_finsetSum _ (fun i _ => hs i)
  unfold lazyLatticeStepComplex
  change _ = ∫ θ, (e : ℂ) * F θ x + (1-(e : ℂ)) *
    (∑ i, (F θ (x+Pi.single i 1) + F θ (x-Pi.single i 1))) / (2*d) ∂μ
  rw [integral_add ((hi _).const_mul _) ((hsum.const_mul _).div_const _),
    integral_const_mul, integral_div, integral_const_mul, integral_finsetSum _ (fun i _ => hs i)]
  simp_rw [integral_add (hi _) (hi _)]
  rfl

/-- Fourier inversion after adding an arbitrary real tilt. The tilt
appears in both the analytic characteristic function and the spatial phase. -/
theorem lazyLatticeTransition_fourier_tilted (e : ℝ) (n : ℕ) (x y : Lattice d)
    (h : Fin d → ℝ) :
    (lazyLatticeTransition e n x y : ℂ) =
      (((2*Real.pi : ℝ) : ℂ)⁻¹)^d * (∫ θ in latticeFourierCube d,
        let w (i : Fin d) := (h i : ℂ) + (θ i : ℂ)*Complex.I
        lazyLatticeCharacteristicComplex e w ^ n *
          Complex.exp (∑ i, w i * (((x-y) i : ℤ) : ℂ))) := by
  let C := (((2*Real.pi : ℝ) : ℂ)⁻¹)^d
  let w (θ : Fin d → ℝ) (i : Fin d) := (h i : ℂ) + (θ i : ℂ)*Complex.I
  have hC : C * ((2*Real.pi : ℝ) : ℂ)^d = 1 := by
    dsimp [C]
    rw [← mul_pow, inv_mul_cancel₀ (by exact_mod_cast (show (2*Real.pi) ≠ 0 by positivity)), one_pow]
  have hw (z : Lattice d) (θ : Fin d → ℝ) :
      Complex.exp (∑ i, w θ i * (z i : ℂ)) =
        Complex.exp (∑ i, (h i : ℂ) * (z i : ℂ)) *
          Complex.exp ((∑ i, (θ i : ℂ) * (z i : ℂ))*Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [w, add_mul, sum_add_distrib, sum_mul]
    congr 1
    exact sum_congr rfl (fun i _ => by ring)
  change _ = C * (∫ θ in latticeFourierCube d,
    lazyLatticeCharacteristicComplex e (w θ)^n *
      Complex.exp (∑ i, w θ i * (((x-y) i : ℤ) : ℂ)))
  induction n generalizing x with
  | zero =>
    change Complex.ofReal (if x = y then (1 : ℝ) else 0) =
      C * (∫ θ in latticeFourierCube d, lazyLatticeCharacteristicComplex e (w θ)^0 *
        Complex.exp (∑ i, w θ i * (((x-y) i : ℤ) : ℂ)))
    simp_rw [pow_zero, one_mul, hw]
    rw [integral_const_mul, integral_lattice_character_complex]
    by_cases hx : x = y
    · subst x
      simp only [ite_true, Complex.ofReal_one, sub_self, Pi.zero_apply, Int.cast_zero, mul_zero,
        sum_const_zero, Complex.exp_zero, one_mul, hC]
    · rw [ite_eq_right hx, ite_eq_right (sub_ne_zero.mpr hx), Complex.ofReal_zero, mul_zero, mul_zero]
  | succ n ih =>
    rw [lazyLatticeTransition_succ, lazyLatticeStepComplex_ofReal]
    simp_rw [ih, ← integral_const_mul]
    rw [lazyLatticeStepComplex_integral_cube e (fun z => by unfold w lazyLatticeCharacteristicComplex; fun_prop)]
    apply setIntegral_congr_fun
    · exact MeasurableSet.pi (to_countable _) (fun _ _ => measurableSet_Ioc)
    · intro θ _
      dsimp only
      rw [show (fun z : Lattice d => C *
          (lazyLatticeCharacteristicComplex e (w θ)^n *
            Complex.exp (∑ i, w θ i * (((z-y) i : ℤ) : ℂ)))) =
          (fun z : Lattice d => (C * lazyLatticeCharacteristicComplex e (w θ)^n) *
            Complex.exp (∑ i, w θ i * (((z-y) i : ℤ) : ℂ))) from
            funext fun _ => (mul_assoc _ _ _).symm, lazyLatticeStepComplex_exp, pow_succ]
      ring


/-- Moving the real tilt outside the integral leaves the usual oscillatory phase. -/
theorem lazyLatticeTransition_fourier_tilt_factor (e : ℝ) (n : ℕ) (x y : Lattice d)
    (h : Fin d → ℝ) :
    (lazyLatticeTransition e n x y : ℂ) =
      (((2*Real.pi : ℝ) : ℂ)⁻¹)^d *
        Complex.exp (∑ i, (h i : ℂ) * (((x-y) i : ℤ) : ℂ)) *
        (∫ θ in latticeFourierCube d,
          lazyLatticeCharacteristicComplex e (fun i => (h i : ℂ) + (θ i : ℂ)*Complex.I)^n *
            Complex.exp ((∑ i, (θ i : ℂ) * (((x-y) i : ℤ) : ℂ))*Complex.I)) := by
  rw [lazyLatticeTransition_fourier_tilted e n x y h, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with θ
  dsimp only
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  simp only [add_mul, sum_add_distrib, sum_mul]
  congr 1
  exact sum_congr rfl (fun i _ => by ring)

/-- The real tilt bounds the norm of the characteristic function at
every Fourier frequency. -/
theorem norm_lazyLatticeCharacteristicComplex_le {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hd : 0 < d) (w : Fin d → ℂ) :
    ‖lazyLatticeCharacteristicComplex e w‖ ≤
      e + (1-e) * (∑ i, Real.cosh (w i).re) / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hcosh (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.cosh z.re := by
    rw [Complex.cosh, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, Real.cosh_eq]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine (norm_add_le _ _).trans_eq ?_
    rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re]
  unfold lazyLatticeCharacteristicComplex
  apply (norm_add_le _ _).trans
  rw [norm_div, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg he, abs_of_nonneg (sub_nonneg.mpr he'), ← Complex.ofReal_natCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd']
  apply add_le_add_right
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (sum_le_sum fun i _ => hcosh (w i))) (sub_nonneg.mpr he')) hd'.le


private theorem complex_cosh_quadratic_error {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.cosh z - (1+z^2/2)‖ ≤ ‖z‖^4 := by
  let P (w : ℂ) := ∑ j ∈ range 4, w^j / (j.factorial : ℂ)
  have hpos : ‖Complex.exp z-P z‖ ≤ ‖z‖^4*(5/96) := by
    have hh := Complex.exp_bound (n := 4) hz (by decide)
    norm_num [Nat.factorial] at hh ⊢
    exact hh
  have hneg : ‖Complex.exp (-z)-P (-z)‖ ≤ ‖z‖^4*(5/96) := by
    have hh := Complex.exp_bound (n := 4) (x := -z) (by simpa only [norm_neg] using hz) (by decide)
    norm_num [Nat.factorial] at hh ⊢
    exact hh
  have hp (w : ℂ) : P w = 1+w+w^2/2+w^3/6 := by
    norm_num [P, sum_range_succ, Nat.factorial]
  rw [Complex.cosh, show (Complex.exp z + Complex.exp (-z))/2 - (1+z^2/2) =
    ((Complex.exp z-P z)+(Complex.exp (-z)-P (-z)))/2 by rw [hp, hp]; ring, norm_div,
    show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hh := (norm_add_le (Complex.exp z-P z) (Complex.exp (-z)-P (-z))).trans (add_le_add hpos hneg)
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  nlinarith only [hh, pow_nonneg (norm_nonneg z) 4]

/-- Fourth-order control of the characteristic function for complex
frequencies in the small-frequency region. -/
theorem lazyLatticeCharacteristicComplex_quadratic {e : ℝ} (he : e ≤ 1) (hd : 0 < d)
    (w : Fin d → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) :
    ‖lazyLatticeCharacteristicComplex e w -
        (1+(((1-e)/(2*d) : ℝ) : ℂ) * ∑ i, (w i)^2)‖ ≤
      ((1-e)/d) * (∑ i, ‖w i‖^2)^2 := by
  let Q := ∑ i, ‖w i‖^2
  let a : ℂ := (1-(e : ℂ))/d
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hEq : lazyLatticeCharacteristicComplex e w -
      (1+(((1-e)/(2*d) : ℝ) : ℂ) * ∑ i, (w i)^2) =
      a * ∑ i, (Complex.cosh (w i) - (1+(w i)^2/2)) := by
    unfold lazyLatticeCharacteristicComplex a
    push_cast
    simp only [sum_sub_distrib, sum_add_distrib, ← sum_div, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
    ring
  have ha : ‖a‖ = (1-e)/d := by
    unfold a
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact div_nonneg (sub_nonneg.mpr he) hd'.le
  rw [hEq, norm_mul, ha]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (sub_nonneg.mpr he) hd'.le)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, ‖w i‖^4 := sum_le_sum fun i _ => complex_cosh_quadratic_error (hw i)
    _ ≤ ∑ i, ‖w i‖^2 * Q := by
      apply sum_le_sum
      intro i hi
      rw [show ‖w i‖^4 = ‖w i‖^2 * ‖w i‖^2 by ring]
      exact mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun j => ‖w j‖^2) (fun _ _ => sq_nonneg _) hi) (sq_nonneg _)
    _ = _ := by rw [← sum_mul, sq]


/-- Comparison with the exponential of the quadratic part at a complex
frequency. Both remainders are bounded by a fourth power of the frequency. -/
theorem lazyLatticeCharacteristicComplex_gaussian_error {e : ℝ}
    (he : 0 ≤ e) (he' : e ≤ 1) (hd : 0 < d) (w : Fin d → ℂ)
    (hw : (∑ i, ‖w i‖^2) ≤ 1) :
    let a := (1-e)/(2*d)
    ‖lazyLatticeCharacteristicComplex e w -
      Complex.exp ((a : ℂ)*∑ i, (w i)^2)‖ ≤ (3*a)*(∑ i, ‖w i‖^2)^2 := by
  let a := (1-e)/(2*d)
  let Q := ∑ i, ‖w i‖^2
  let z := (a : ℂ)*∑ i, (w i)^2
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr he') (by positivity)
  have ha' : a ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hwi (i : Fin d) : ‖w i‖ ≤ 1 := by
    have hh : ‖w i‖^2 ≤ Q := single_le_sum (f := fun j => ‖w j‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
    exact (abs_le.mp ((sq_le_one_iff_abs_le_one (a := ‖w i‖)).mp (hh.trans hw))).2
  have hz : ‖z‖ ≤ a*Q := by
    dsimp [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (by simp only [norm_pow, Q]; rfl)) ha
  have hz' : ‖z‖ ≤ 1 := hz.trans ((mul_le_of_le_one_right ha hw).trans (by linarith))
  have h₁ := lazyLatticeCharacteristicComplex_quadratic he' hd w hwi
  have hc : (1-e)/d = 2*a := by dsimp [a]; ring
  change ‖lazyLatticeCharacteristicComplex e w - (1+z)‖ ≤ (1-e)/d * Q^2 at h₁
  rw [hc] at h₁
  have h₂ : ‖Complex.exp z - (1+z)‖ ≤ a*Q^2 := by
    have hh := Complex.norm_exp_sub_one_sub_id_le hz'
    rw [show Complex.exp z - 1 - z = Complex.exp z - (1+z) by ring] at hh
    apply hh.trans (le_trans (pow_le_pow_left₀ (norm_nonneg z) hz 2) ?_)
    have hh' : a^2 ≤ a := by nlinarith only [mul_nonneg ha (show 0 ≤ 1-a by linarith)]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hh' (sq_nonneg Q)
  change ‖lazyLatticeCharacteristicComplex e w - Complex.exp z‖ ≤ _
  calc
    _ = ‖(lazyLatticeCharacteristicComplex e w - (1+z)) - (Complex.exp z - (1+z))‖ := by
      congr 1
      ring
    _ ≤ _ := norm_sub_le _ _
    _ ≤ 2*a*Q^2 + a*Q^2 := add_le_add h₁ h₂
    _ = _ := by ring

private theorem normSq_complex_tilt (h θ : ℝ) :
    ‖(h : ℂ) + (θ : ℂ)*Complex.I‖^2 = h^2+θ^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im, sq]

/-- A small real tilt retains Gaussian decay in the Fourier variable. -/
theorem lazyLatticeCharacteristicComplex_tilt_near {e : ℝ}
    (he : 0 ≤ e) (he' : e ≤ 1) (hd : 0 < d) (h θ : Fin d → ℝ)
    (hsmall : (∑ i, h i^2) + (∑ i, θ i^2) ≤ 1/12) :
    let a := (1-e)/(2*d)
    let u := ∑ i, h i^2
    let v := ∑ i, θ i^2
    ‖lazyLatticeCharacteristicComplex e (fun i => (h i : ℂ) + (θ i : ℂ)*Complex.I)‖ ≤
      Real.exp (2*a*u-a*v/2) := by
  let a := (1-e)/(2*d)
  let u := ∑ i, h i^2
  let v := ∑ i, θ i^2
  let w (i : Fin d) := (h i : ℂ) + (θ i : ℂ)*Complex.I
  let z := (a : ℂ)*∑ i, (w i)^2
  have hu : 0 ≤ u := sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ v := sum_nonneg fun _ _ => sq_nonneg _
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr he') (by positivity)
  have ha' : a ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hQ : (∑ i, ‖w i‖^2) = u+v := by simp only [w, normSq_complex_tilt, sum_add_distrib, u, v]
  have hz : z.re = a*(u-v) := by
    simp only [z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum]
    congr 1
    unfold u v w
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp [pow_two, Complex.mul_re, Complex.mul_im]
  have hsmall' : u+v ≤ 1/12 := hsmall
  have hdiff := lazyLatticeCharacteristicComplex_gaussian_error he he' hd w
    (hQ.trans_le (hsmall'.trans (by norm_num)))
  change ‖lazyLatticeCharacteristicComplex e w - Complex.exp z‖ ≤ _ at hdiff
  rw [hQ] at hdiff
  have heq : ‖Complex.exp z‖ = Real.exp (a*(u-v)) := by rw [Complex.norm_exp, hz]
  have hlow : (1/2 : ℝ) ≤ Real.exp (a*(u-v)) := by
    have hav : a*v ≤ 1/2 := (mul_le_of_le_one_right ha (by linarith)).trans ha'
    linarith only [Real.add_one_le_exp (a*(u-v)), hav, mul_nonneg ha hu]
  have hbound : 3*a*(u+v)^2 ≤ Real.exp (a*(u-v)) * (6*a*(u+v)^2) := by
    nlinarith only [mul_le_mul_of_nonneg_right hlow (show 0 ≤ 6*a*(u+v)^2 by positivity)]
  have hbound' : a*(u-v)+6*a*(u+v)^2 ≤ 2*a*u-a*v/2 := by
    have hh := mul_le_mul_of_nonneg_left hsmall' (mul_nonneg ha (add_nonneg hu hv))
    nlinarith only [hh, mul_nonneg ha hu]
  change ‖lazyLatticeCharacteristicComplex e w‖ ≤ _
  calc
    _ ≤ ‖lazyLatticeCharacteristicComplex e w - Complex.exp z‖ + ‖Complex.exp z‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        (lazyLatticeCharacteristicComplex e w - Complex.exp z) (Complex.exp z)
    _ ≤ 3*a*(u+v)^2 + Real.exp (a*(u-v)) := add_le_add hdiff (le_of_eq heq)
    _ ≤ Real.exp (a*(u-v)) * (1+6*a*(u+v)^2) := by linarith only [hbound]
    _ ≤ Real.exp (a*(u-v)) * Real.exp (6*a*(u+v)^2) :=
      mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp (6*a*(u+v)^2))
        (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hbound'


private theorem norm_pow_sub_pow_le_of_bound {x y : ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (n : ℕ) :
    ‖x^n-y^n‖ ≤ ‖x-y‖ * n * B^(n-1) := by
  rw [← geom_sum₂_mul x y n, norm_mul, mul_assoc, mul_comm ‖x-y‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ∑ i ∈ range n, ‖x^i*y^(n-1-i)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ range n, B^(n-1) := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul, norm_pow, norm_pow, show B^(n-1) = B^i*B^(n-1-i) by
        rw [← pow_add, show i+(n-1-i) = n-1 by have := mem_range.mp hi; omega]]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _)
        (pow_le_pow_left₀ (norm_nonneg _) hy _) (pow_nonneg (norm_nonneg _) _) (pow_nonneg hB _)
    _ = _ := by simp

/-- Pointwise error for the tilted multiplier after raising it to the
number of steps. -/
theorem lazyLatticeCharacteristicComplex_pow_tilt_error {e : ℝ}
    (he : 0 ≤ e) (he' : e ≤ 1) (hd : 0 < d) (n : ℕ) (h θ : Fin d → ℝ)
    (hsmall : (∑ i, h i^2) + (∑ i, θ i^2) ≤ 1/12) :
    let a := (1-e)/(2*d)
    let u := ∑ i, h i^2
    let v := ∑ i, θ i^2
    let w (i : Fin d) := (h i : ℂ) + (θ i : ℂ)*Complex.I
    ‖lazyLatticeCharacteristicComplex e w ^ n -
      Complex.exp ((n : ℂ)*(a : ℂ)*∑ i, (w i)^2)‖ ≤
      3*a*(u+v)^2 * n * Real.exp ((2*a*u-a*v/2)*((n-1 : ℕ) : ℝ)) := by
  let a := (1-e)/(2*d)
  let u := ∑ i, h i^2
  let v := ∑ i, θ i^2
  let w (i : Fin d) := (h i : ℂ) + (θ i : ℂ)*Complex.I
  let z := (a : ℂ)*∑ i, (w i)^2
  let B := Real.exp (2*a*u-a*v/2)
  have hu : 0 ≤ u := sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ v := sum_nonneg fun _ _ => sq_nonneg _
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr he') (by positivity)
  have hQ : (∑ i, ‖w i‖^2) = u+v := by simp only [w, normSq_complex_tilt, sum_add_distrib, u, v]
  have hz : z.re = a*(u-v) := by
    simp only [z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum]
    congr 1
    unfold u v w
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp [pow_two, Complex.mul_re, Complex.mul_im]
  have hg : ‖Complex.exp z‖ ≤ B := by
    rw [Complex.norm_exp, hz]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg ha hu, mul_nonneg ha hv])
  have hφ : ‖lazyLatticeCharacteristicComplex e w‖ ≤ B :=
    lazyLatticeCharacteristicComplex_tilt_near he he' hd h θ hsmall
  have hdiff := lazyLatticeCharacteristicComplex_gaussian_error he he' hd w
    (hQ.trans_le (hsmall.trans (by norm_num)))
  change ‖lazyLatticeCharacteristicComplex e w - Complex.exp z‖ ≤ _ at hdiff
  rw [hQ] at hdiff
  change ‖lazyLatticeCharacteristicComplex e w ^ n -
    Complex.exp ((n : ℂ)*(a : ℂ)*∑ i, (w i)^2)‖ ≤ _
  rw [mul_assoc (n : ℂ), Complex.exp_natCast_mul]
  apply (norm_pow_sub_pow_le_of_bound (Real.exp_pos _).le hφ hg n).trans
  rw [← Real.exp_natCast_mul, mul_comm ((↑(n-1 : ℕ)) : ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff (Nat.cast_nonneg _))
    (Real.exp_pos _).le


private theorem cosh_tilt_sub_cos_le {h θ : ℝ} (hh : |h| ≤ 1) :
    ‖Complex.cosh ((h : ℂ) + (θ : ℂ)*Complex.I) - (Real.cos θ : ℂ)‖ ≤ 2*|h| := by
  let v := (θ : ℂ)*Complex.I
  have hzero : Complex.cosh v = (Real.cos θ : ℂ) := by
    dsimp [v]
    rw [Complex.cosh_mul_I, Complex.ofReal_cos]
  have hphase : ‖Complex.exp v‖ = 1 := by
    rw [Complex.norm_exp]
    simp [v, Complex.mul_re]
  have hphase' : ‖Complex.exp (-v)‖ = 1 := by
    rw [Complex.norm_exp, Complex.neg_re]
    simp [v, Complex.mul_re]
  have hpos : ‖Complex.exp (h : ℂ) - 1‖ ≤ 2*|h| := by
    apply Complex.norm_exp_sub_one_le (by simpa [Real.norm_eq_abs] using hh) |>.trans_eq
    simp [Real.norm_eq_abs]
  have hneg : ‖Complex.exp (-(h : ℂ)) - 1‖ ≤ 2*|h| := by
    apply Complex.norm_exp_sub_one_le (by simpa [Real.norm_eq_abs] using hh) |>.trans_eq
    simp [Real.norm_eq_abs]
  change ‖Complex.cosh ((h : ℂ)+v) - _‖ ≤ _
  rw [← hzero, Complex.cosh, Complex.cosh, Complex.exp_add, neg_add, Complex.exp_add,
    show (Complex.exp (h : ℂ)*Complex.exp v + Complex.exp (-(h : ℂ))*Complex.exp (-v))/2 -
      (Complex.exp v + Complex.exp (-v))/2 =
      ((Complex.exp (h : ℂ)-1)*Complex.exp v +
        (Complex.exp (-(h : ℂ))-1)*Complex.exp (-v))/2 by ring,
    norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hphase, hphase', mul_one, mul_one]
  linarith only [hpos, hneg]

/-- A uniform perturbation estimate for changing the real part of the
frequency, independently of the imaginary part. -/
theorem lazyLatticeCharacteristicComplex_tilt_sub_le {e η : ℝ}
    (he : 0 ≤ e) (he' : e ≤ 1) (hd : 0 < d) (hη : η ≤ 1)
    (h θ : Fin d → ℝ) (hh : ∀ i, |h i| ≤ η) :
    ‖lazyLatticeCharacteristicComplex e (fun i => (h i : ℂ)+(θ i : ℂ)*Complex.I) -
      (lazyLatticeCharacteristic e θ : ℂ)‖ ≤ 2*η := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let F (i : Fin d) := Complex.cosh ((h i : ℂ)+(θ i : ℂ)*Complex.I) - (Real.cos (θ i) : ℂ)
  have heq : lazyLatticeCharacteristicComplex e (fun i => (h i : ℂ)+(θ i : ℂ)*Complex.I) -
      (lazyLatticeCharacteristic e θ : ℂ) = (1-(e : ℂ))*(∑ i, F i)/d := by
    unfold lazyLatticeCharacteristicComplex lazyLatticeCharacteristic F
    push_cast
    rw [sum_sub_distrib]
    ring
  rw [heq, norm_div, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_natCast, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr he'), abs_of_pos hd']
  apply (div_le_iff₀ hd').mpr
  have hsum : ‖∑ i, F i‖ ≤ (d : ℝ)*(2*η) := by
    calc
      _ ≤ ∑ i, ‖F i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin d, (2*η) := sum_le_sum fun i _ =>
        (cosh_tilt_sub_cos_le ((hh i).trans hη)).trans (by linarith [hh i])
      _ = _ := by simp
  have hη0 : 0 ≤ η := (abs_nonneg (h ⟨0, hd⟩)).trans (hh _)
  linarith only [mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr he'),
    mul_nonneg he (show 0 ≤ (d : ℝ)*(2*η) by positivity)]

/-- The spectral bound on frequencies separated from zero survives a
sufficiently small real tilt, uniformly in the tilt and frequency. -/
theorem lazyLatticeCharacteristicComplex_uniform_away_zero {e δ : ℝ}
    (he : 0 < e) (he' : e < 1) (hd : 0 < d) (hδ : 0 < δ) :
    ∃ η > 0, ∃ ρ ∈ Ico (0 : ℝ) 1, ∀ (h θ : Fin d → ℝ),
      (∀ i, |h i| ≤ η) → (∀ i, |θ i| ≤ Real.pi) → δ ≤ (∑ i, θ i^2) →
        ‖lazyLatticeCharacteristicComplex e (fun i => (h i : ℂ)+(θ i : ℂ)*Complex.I)‖ ≤ ρ := by
  obtain ⟨q, hq, hfar⟩ := lazyLatticeCharacteristic_uniform_away_zero he he' hd hδ
  obtain ⟨hq0, hq1⟩ := hq
  let η := (1-q)/4
  refine ⟨η, by dsimp [η]; linarith, (1+q)/2, ⟨by linarith, by linarith⟩, ?_⟩
  intro h θ hh hθ hδθ
  let f := lazyLatticeCharacteristicComplex e (fun i => (h i : ℂ)+(θ i : ℂ)*Complex.I)
  let g := (lazyLatticeCharacteristic e θ : ℂ)
  have hdiff : ‖f-g‖ ≤ 2*η :=
    lazyLatticeCharacteristicComplex_tilt_sub_le he.le he'.le hd (by dsimp [η]; linarith) h θ hh
  have hg : ‖g‖ ≤ q := by
    rw [show g = (lazyLatticeCharacteristic e θ : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs]
    exact hfar θ hθ hδθ
  calc
    ‖f‖ ≤ ‖f-g‖+‖g‖ := by simpa only [sub_add_cancel] using norm_add_le (f-g) g
    _ ≤ 2*η+q := add_le_add hdiff hg
    _ = _ := by dsimp [η]; ring


/-- The integrated tilted error on a fixed small ball. The fourth power
of the tilt is retained as a separate term in the Gaussian integral. -/
theorem lazyLatticeCharacteristicComplex_integral_near_error {e : ℝ}
    (he : 0 ≤ e) (he' : e < 1) (hd : 0 < d) (n : ℕ) (hn : 2 ≤ n)
    (h : Fin d → ℝ) (hh : (∑ i, h i^2) ≤ 1/24) :
    let a := (1-e)/(2*d)
    let u := ∑ i, h i^2
    let N := (n : ℝ)
    let t := a*N/4
    (∫ θ in {θ : Fin d → ℝ | (∑ i, θ i^2) ≤ 1/24},
      let w (i : Fin d) := (h i : ℂ)+(θ i : ℂ)*Complex.I
      ‖lazyLatticeCharacteristicComplex e w ^ n -
        Complex.exp ((n : ℂ)*(a : ℂ)*∑ i, (w i)^2)‖) ≤
      6*a*N*(u^2+8/t^2) * Real.exp (2*a*u*N) * (Real.pi/(t/2))^((d : ℝ)/2) := by
  let a := (1-e)/(2*d)
  let u := ∑ i, h i^2
  let v (θ : Fin d → ℝ) := ∑ i, θ i^2
  let N := (n : ℝ)
  let t := a*N/4
  let M := 6*a*N*(u^2+8/t^2) * Real.exp (2*a*u*N)
  let K := {θ : Fin d → ℝ | v θ ≤ 1/24}
  let w (θ : Fin d → ℝ) (i : Fin d) := (h i : ℂ)+(θ i : ℂ)*Complex.I
  let F (θ : Fin d → ℝ) :=
    ‖lazyLatticeCharacteristicComplex e (w θ)^n -
      Complex.exp ((n : ℂ)*(a : ℂ)*∑ i, (w θ i)^2)‖
  let G (θ : Fin d → ℝ) := M*Real.exp (-(t/2)*v θ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < n by omega)
  have ht : 0 < t := by dsimp [t]; positivity
  have hu : 0 ≤ u := sum_nonneg fun _ _ => sq_nonneg _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hK : MeasurableSet K := (isClosed_le (by unfold v; fun_prop) continuous_const).measurableSet
  have hG : Integrable G :=
    (integrable_lattice_gaussian (show 0 < t/2 by positivity)).const_mul M
  have hFG (θ : Fin d → ℝ) (hθ : θ ∈ K) : F θ ≤ G θ := by
    have hv : 0 ≤ v θ := sum_nonneg fun _ _ => sq_nonneg _
    have hn' : N/2 ≤ ((n-1 : ℕ) : ℝ) := by
      dsimp [N]
      rw [Nat.cast_sub (by omega)]
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      norm_num
      linarith
    have hn'' : ((n-1 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr (Nat.sub_le _ _)
    have hE : Real.exp ((2*a*u-a*v θ/2)*((n-1 : ℕ) : ℝ)) ≤
        Real.exp (2*a*u*N) * Real.exp (-(t*v θ)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      dsimp [t]
      nlinarith only [mul_le_mul_of_nonneg_left hn'' (show 0 ≤ 2*a*u by positivity),
        mul_le_mul_of_nonneg_left hn' (show 0 ≤ a*v θ/2 by positivity)]
    have hE' : Real.exp (-(t*v θ)) ≤ Real.exp (-(t/2)*v θ) :=
      Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg ht.le hv])
    have hs : u+v θ ≤ 1/12 := by
      change v θ ≤ 1/24 at hθ
      linarith only [hh, hθ]
    have hpow : (u+v θ)^2 ≤ 2*(u^2+(v θ)^2) := by nlinarith [sq_nonneg (u-v θ)]
    calc
      _ ≤ 3*a*(u+v θ)^2*N*Real.exp ((2*a*u-a*v θ/2)*((n-1 : ℕ) : ℝ)) :=
        lazyLatticeCharacteristicComplex_pow_tilt_error he he'.le hd n h θ hs
      _ ≤ (3*a*(2*(u^2+(v θ)^2))*N)*(Real.exp (2*a*u*N)*Real.exp (-(t*v θ))) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (by positivity)) hN.le) hE (by positivity) (by positivity)
      _ = (6*a*N*Real.exp (2*a*u*N)) *
          (u^2*Real.exp (-(t*v θ)) + (v θ)^2*Real.exp (-(t*v θ))) := by ring
      _ ≤ _ := by
        have hq := sq_mul_exp_neg_le hv ht
        rw [show -(t*v θ/2) = -(t/2)*v θ by ring] at hq
        have hh' := mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hE' (sq_nonneg u)) hq)
          (show 0 ≤ 6*a*N*Real.exp (2*a*u*N) by positivity)
        apply hh'.trans_eq
        dsimp [G, M]
        ring
  have hF : IntegrableOn F K := by
    refine hG.integrableOn.mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      unfold F w lazyLatticeCharacteristicComplex
      fun_prop
    · filter_upwards [ae_restrict_mem hK] with θ hθ
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hFG θ hθ
  change (∫ θ in K, F θ) ≤ _
  apply ((setIntegral_mono_on hF hG.integrableOn hK hFG).trans
    (setIntegral_le_integral hG (Filter.Eventually.of_forall fun θ =>
      mul_nonneg hM (Real.exp_pos _).le))).trans_eq
  have hg : (∫ θ : Fin d → ℝ, Real.exp (-(t/2)*v θ)) =
      (Real.pi/(t/2))^((d : ℝ)/2) := by
    simpa [v] using lattice_gaussian_fourier_integral (show 0 < t/2 by positivity)
      (0 : Fin d → ℝ)
  show (∫ θ, M*Real.exp (-(t/2)*v θ)) = _
  rw [integral_const_mul, hg]


private theorem tilted_gaussian_integrand (a : ℝ) (h z θ : Fin d → ℝ) :
    Complex.exp ((a : ℂ)*∑ i, ((h i : ℂ)+(θ i : ℂ)*Complex.I)^2) *
      Complex.exp ((∑ i, (θ i : ℂ)*(z i : ℂ))*Complex.I) =
    Complex.exp ((a : ℂ)*∑ i, (h i : ℂ)^2) *
      Complex.exp (-(a : ℂ)*∑ i, (θ i : ℂ)^2 +
        ∑ i, ((2*(a : ℂ)*(h i : ℂ)+(z i : ℂ))*Complex.I)*(θ i : ℂ)) := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [add_sq, mul_pow, Complex.I_sq]
  ring

/-- The Gaussian Fourier integral is unchanged by the real tilt once the
displacement factor is restored. -/
theorem lattice_gaussian_fourier_integral_tilted {a : ℝ} (ha : 0 < a)
    (h z : Fin d → ℝ) :
    Complex.exp (∑ i, (h i : ℂ)*(z i : ℂ)) *
      (∫ θ : Fin d → ℝ,
        Complex.exp ((a : ℂ)*∑ i, ((h i : ℂ)+(θ i : ℂ)*Complex.I)^2) *
          Complex.exp ((∑ i, (θ i : ℂ)*(z i : ℂ))*Complex.I)) =
      (((Real.pi/a)^((d : ℝ)/2) * Real.exp (-(∑ i, z i^2)/(4*a)) : ℝ) : ℂ) := by
  simp_rw [tilted_gaussian_integrand]
  let c (i : Fin d) : ℂ := (2*(a : ℂ)*(h i : ℂ)+(z i : ℂ))*Complex.I
  have ha' : 0 < (a : ℂ).re := ha
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  change _ * (∫ θ : Fin d → ℝ, Complex.exp ((a : ℂ)*∑ i, (h i : ℂ)^2) *
    Complex.exp (-(a : ℂ)*∑ i, (θ i : ℂ)^2+∑ i, c i*(θ i : ℂ))) = _
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sum_add ha' c, Fintype.card_fin]
  have he : ((d : ℂ)/2) = (((d : ℝ)/2 : ℝ) : ℂ) := by push_cast; rfl
  have hz : ∑ i, (h i : ℂ)*(z i : ℂ) + (a : ℂ)*(∑ i, (h i : ℂ)^2) +
      (∑ i, c i^2)/(4*(a : ℂ)) =
      - (∑ i, (z i : ℂ)^2)/(4*(a : ℂ)) := by
    simp only [mul_sum, sum_div, ← sum_add_distrib, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    unfold c
    rw [mul_pow, Complex.I_sq]
    field_simp
    ring
  rw [he, ← Complex.ofReal_div, ← Complex.ofReal_cpow (by positivity)]
  calc
    _ = (((Real.pi/a)^((d : ℝ)/2) : ℝ) : ℂ) *
        Complex.exp (∑ i, (h i : ℂ)*(z i : ℂ) + (a : ℂ)*(∑ i, (h i : ℂ)^2) +
          (∑ i, c i^2)/(4*(a : ℂ))) := by
      rw [Complex.exp_add, Complex.exp_add]
      ring
    _ = _ := by rw [hz]; push_cast; rfl

private theorem norm_tilted_gaussian_integrand (a : ℝ) (h z θ : Fin d → ℝ) :
    ‖Complex.exp ((a : ℂ)*∑ i, ((h i : ℂ)+(θ i : ℂ)*Complex.I)^2) *
      Complex.exp ((∑ i, (θ i : ℂ)*(z i : ℂ))*Complex.I)‖ =
      Real.exp (a*(∑ i, h i^2)) * Real.exp (-a*(∑ i, θ i^2)) := by
  rw [tilted_gaussian_integrand, norm_mul, Complex.norm_exp, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im, Complex.re_sum, pow_two]

/-- Exponentially small Gaussian tail in the tilted comparison. -/
theorem lattice_gaussian_fourier_integral_tilted_far_bound {a δ : ℝ} (ha : 0 < a)
    (h z : Fin d → ℝ) :
    ‖∫ θ in {θ : Fin d → ℝ | (∑ i, θ i^2) ≤ δ}ᶜ,
      Complex.exp ((a : ℂ)*∑ i, ((h i : ℂ)+(θ i : ℂ)*Complex.I)^2) *
        Complex.exp ((∑ i, (θ i : ℂ)*(z i : ℂ))*Complex.I)‖ ≤
      Real.exp (a*(∑ i, h i^2)-a*δ/2) * (2*Real.pi/a)^((d : ℝ)/2) := by
  let v (θ : Fin d → ℝ) := ∑ i, θ i^2
  let u := ∑ i, h i^2
  let S := {θ | v θ ≤ δ}ᶜ
  let F (θ : Fin d → ℝ) := Complex.exp ((a : ℂ)*∑ i, ((h i : ℂ)+(θ i : ℂ)*Complex.I)^2) *
    Complex.exp ((∑ i, (θ i : ℂ)*(z i : ℂ))*Complex.I)
  let G (θ : Fin d → ℝ) := Real.exp (a*u-a*δ/2) * Real.exp (-(a/2)*v θ)
  have hF : Integrable F := by
    apply ((integrable_lattice_gaussian ha).const_mul (Real.exp (a*u))).mono'
    · exact Continuous.aestronglyMeasurable (by unfold F; fun_prop)
    · exact Filter.Eventually.of_forall fun θ => (norm_tilted_gaussian_integrand a h z θ).le
  have hG : Integrable G := (integrable_lattice_gaussian (show 0 < a/2 by positivity)).const_mul _
  have hS : MeasurableSet S := (isClosed_le (by unfold v; fun_prop) continuous_const).measurableSet.compl
  have hFG (θ : Fin d → ℝ) (hθ : θ ∈ S) : ‖F θ‖ ≤ G θ := by
    have hθ' : δ ≤ v θ := (lt_of_not_ge hθ).le
    unfold F G
    rw [norm_tilted_gaussian_integrand, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    change a*u + -a*v θ ≤ a*u-a*δ/2+ -(a/2)*v θ
    nlinarith only [mul_le_mul_of_nonneg_left hθ' ha.le]
  change ‖∫ θ in S, F θ‖ ≤ _
  calc
    _ ≤ ∫ θ in S, ‖F θ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ θ in S, G θ := setIntegral_mono_on hF.norm.integrableOn hG.integrableOn hS hFG
    _ ≤ ∫ θ, G θ := setIntegral_le_integral hG (Filter.Eventually.of_forall fun _ =>
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = _ := by
      unfold G
      rw [integral_const_mul]
      have h0 : (∫ θ : Fin d → ℝ, Real.exp (-(a/2)*v θ)) = (Real.pi/(a/2))^((d : ℝ)/2) := by
        simpa [v] using lattice_gaussian_fourier_integral (show 0 < a/2 by positivity) (0 : Fin d → ℝ)
      rw [h0, show Real.pi/(a/2) = 2*Real.pi/a by ring]


/-- Tilted Fourier comparison, with the near and far bounds assembled
before choosing a displacement-dependent tilt. -/
theorem lazyLatticeTransition_gaussian_tilt_error {e : ℝ}
    (he : 0 < e) (he' : e < 1) (hd : 0 < d) :
    ∃ η > 0, ∃ ρ ∈ Ico (0 : ℝ) 1, ∀ (n : ℕ), 2 ≤ n →
      ∀ (x y : Lattice d) (h : Fin d → ℝ), (∀ i, |h i| ≤ η) →
      (∑ i, h i^2) ≤ 1/24 →
      let a := (1-e)/(2*d)
      let N := (n : ℝ)
      let t := a*N/4
      let z (i : Fin d) := (((x-y) i : ℤ) : ℝ)
      let u := ∑ i, h i^2
      |lazyLatticeTransition e n x y -
        (2*Real.pi)⁻¹^d * (Real.pi/(a*N))^((d : ℝ)/2) *
          Real.exp (-(∑ i, z i^2)/(4*(a*N)))| ≤
        (2*Real.pi)⁻¹^d * Real.exp (∑ i, h i*z i) *
          (6*a*N*(u^2+8/t^2)*Real.exp (2*a*u*N)*(Real.pi/(t/2))^((d : ℝ)/2)
            + (2*Real.pi)^d*ρ^n
            + Real.exp (a*N*u-a*N/48)*(2*Real.pi/(a*N))^((d : ℝ)/2)) := by
  obtain ⟨η, hη, ρ, hρ, hfar⟩ :=
    lazyLatticeCharacteristicComplex_uniform_away_zero he he' hd (δ := 1/24) (by norm_num)
  refine ⟨η, hη, ρ, hρ, ?_⟩
  intro n hn x y h hh hu
  dsimp only
  let a := (1-e)/(2*d)
  let N := (n : ℝ)
  let t := a*N/4
  let z (i : Fin d) := (((x-y) i : ℤ) : ℝ)
  let u := ∑ i, h i^2
  let v (θ : Fin d → ℝ) := ∑ i, θ i^2
  let K := {θ : Fin d → ℝ | v θ ≤ 1/24}
  let S := latticeFourierCube d
  let w (θ : Fin d → ℝ) (i : Fin d) := (h i : ℂ)+(θ i : ℂ)*Complex.I
  let phase (θ : Fin d → ℝ) := Complex.exp ((∑ i, (θ i : ℂ)*(z i : ℂ))*Complex.I)
  let f (θ : Fin d → ℝ) := lazyLatticeCharacteristicComplex e (w θ)^n * phase θ
  let g (θ : Fin d → ℝ) := Complex.exp (((a*N : ℝ) : ℂ)*∑ i, (w θ i)^2) * phase θ
  let C := (2*Real.pi)⁻¹^d
  let P := Real.exp (∑ i, h i*z i)
  have ha : 0 < a := by dsimp [a]; positivity
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < n by omega)
  have hK : MeasurableSet K := (isClosed_le (by unfold v; fun_prop) continuous_const).measurableSet
  have hS : MeasurableSet S := MeasurableSet.pi (to_countable _) (fun _ _ => measurableSet_Ioc)
  have hsub : K ⊆ S := by
    intro θ hθ i _
    have hqi : θ i^2 ≤ v θ := single_le_sum (f := fun i => θ i^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
    have hθ' : v θ ≤ 1 := (show v θ ≤ 1/24 from hθ).trans (by norm_num)
    have hp : 1 < Real.pi := by linarith [Real.pi_gt_three]
    have habs := (sq_le_one_iff_abs_le_one (a := θ i)).mp (hqi.trans hθ')
    exact ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2.trans hp.le⟩
  have hf : IntegrableOn f S := by
    apply integrableOn_latticeFourierCube
    unfold f w phase lazyLatticeCharacteristicComplex
    fun_prop
  have hg : Integrable g := by
    apply ((integrable_lattice_gaussian (mul_pos ha hN)).const_mul (Real.exp (a*N*u))).mono'
      (Continuous.aestronglyMeasurable (by unfold g w phase; fun_prop))
    exact Filter.Eventually.of_forall fun θ => (norm_tilted_gaussian_integrand (a*N) h z θ).le
  have hphase (θ : Fin d → ℝ) : ‖phase θ‖ = 1 := by
    have hc : (∑ i, (θ i : ℂ)*(z i : ℂ)) = ((∑ i, θ i*z i : ℝ) : ℂ) := by push_cast; rfl
    simp only [phase, Complex.norm_exp, hc, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, Real.exp_zero]
  have hnear : ‖(∫ θ in K, f θ) - ∫ θ in K, g θ‖ ≤
      6*a*N*(u^2+8/t^2)*Real.exp (2*a*u*N)*(Real.pi/(t/2))^((d : ℝ)/2) := by
    rw [← integral_sub (hf.mono_set hsub) hg.integrableOn]
    apply (norm_integral_le_integral_norm _).trans
    have heq (θ : Fin d → ℝ) : ‖f θ - g θ‖ =
        ‖lazyLatticeCharacteristicComplex e (w θ)^n -
          Complex.exp ((n : ℂ)*(a : ℂ)*∑ i, (w θ i)^2)‖ := by
      unfold f g
      rw [← sub_mul, norm_mul, hphase, mul_one]
      push_cast
      rw [mul_comm (a : ℂ) (N : ℂ)]
      simp only [N, Complex.ofReal_natCast]
    simp_rw [heq]
    exact lazyLatticeCharacteristicComplex_integral_near_error he.le he' hd n hn h hu
  have hfarf : ‖∫ θ in S \ K, f θ‖ ≤ (2*Real.pi)^d*ρ^n := by
    have hvol : volume S = ENNReal.ofReal ((2*Real.pi)^d) := by
      unfold S latticeFourierCube
      rw [volume_pi, Measure.pi_pi]
      simp only [Real.volume_Ioc, sub_neg_eq_add, prod_const, card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by positivity), two_mul]
    have hsk : volume (S \ K) ≤ volume S := measure_mono sdiff_subset
    have hfin : volume (S \ K) ≠ ⊤ := (hsk.trans_lt (hvol ▸ ENNReal.ofReal_lt_top)).ne
    have hm : (volume (S \ K)).toReal ≤ (2*Real.pi)^d := by
      rw [← ENNReal.toReal_ofReal (show 0 ≤ (2*Real.pi)^d by positivity)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsk.trans_eq hvol)
    calc
      _ ≤ ∫ θ in S \ K, ‖f θ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ θ in S \ K, ρ^n := by
        apply setIntegral_mono_on (hf.mono_set sdiff_subset).norm (integrableOn_const hfin) (hS.diff hK)
        intro θ hθ
        have hbox (i : Fin d) : |θ i| ≤ Real.pi :=
          abs_le.mpr ⟨(hθ.1 i (mem_univ i)).1.le, (hθ.1 i (mem_univ i)).2⟩
        have hs : (1 : ℝ)/24 ≤ v θ := (lt_of_not_ge hθ.2).le
        unfold f
        rw [norm_mul, hphase, mul_one, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hfar h θ hh hbox hs) _
      _ = (volume (S \ K)).toReal * ρ^n := by rw [setIntegral_const, smul_eq_mul]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right hm (pow_nonneg hρ.1 _)
  have hfarg : ‖∫ θ in Kᶜ, g θ‖ ≤ Real.exp (a*N*u-a*N/48)*(2*Real.pi/(a*N))^((d : ℝ)/2) := by
    have hh' := lattice_gaussian_fourier_integral_tilted_far_bound (δ := 1/24) (mul_pos ha hN) h z
    convert hh' using 1
    congr 2
    ring
  have hP : (P : ℂ) = Complex.exp (∑ i, (h i : ℂ)*(z i : ℂ)) := by
    unfold P
    push_cast
    rfl
  have ht : (lazyLatticeTransition e n x y : ℂ) = (C : ℂ)*(P : ℂ)*∫ θ in S, f θ := by
    rw [hP]
    unfold C
    simpa only [Complex.ofReal_pow, Complex.ofReal_inv, S, f, phase, w, z, Complex.ofReal_intCast] using
      lazyLatticeTransition_fourier_tilt_factor e n x y h
  have hgauss : (P : ℂ)*(∫ θ, g θ) =
      (((Real.pi/(a*N))^((d : ℝ)/2)*Real.exp (-(∑ i, z i^2)/(4*(a*N))) : ℝ) : ℂ) := by
    rw [hP]
    exact lattice_gaussian_fourier_integral_tilted (mul_pos ha hN) h z
  have hsplitf := setIntegral_sdiff hK hf hsub
  have hsplitg := integral_add_compl hK hg
  have hsplit : (∫ θ in S, f θ) - ∫ θ, g θ =
      ((∫ θ in K, f θ) - ∫ θ in K, g θ) + (∫ θ in S \ K, f θ) - ∫ θ in Kᶜ, g θ := by
    rw [← hsplitg, hsplitf]
    ring
  change |lazyLatticeTransition e n x y -
      C*(Real.pi/(a*N))^((d : ℝ)/2)*Real.exp (-(∑ i, z i^2)/(4*(a*N)))| ≤ _
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, ht, mul_assoc C,
    Complex.ofReal_mul, ← hgauss, ← mul_assoc, ← mul_sub, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ C by dsimp [C]; positivity), abs_of_nonneg (show 0 ≤ P by dsimp [P]; positivity)]
  apply mul_le_mul_of_nonneg_left _ (by dsimp [C, P]; positivity)
  rw [hsplit]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hnear hfarf)) hfarg)


/-- The intermediate-time estimate in the lattice Green expansion.
The exponential tilt is proportional to displacement divided by time. -/
theorem lazyLatticeTransition_gaussian_intermediate {e : ℝ}
    (he : 0 < e) (he' : e < 1) (hd : 3 ≤ d) :
    ∃ A > 0, ∃ c > 0, ∀ (n : ℕ), 2 ≤ n → ∀ x y : Lattice d,
      let s := latticeDistance x y
      let a := (1-e)/(2*d)
      let N := (n : ℝ)
      let b := (d : ℝ)/2
      s ≤ N → N ≤ s^2 →
      |lazyLatticeTransition e n x y -
        (2*Real.pi)⁻¹^d * (Real.pi/(a*N))^b * Real.exp (-s^2/(4*(a*N)))| ≤
      A * ((s^2/N)^(((d+3 : ℕ) : ℝ)/2) * N^(-(b+1)) * Real.exp (-(c*s^2/N)) +
        N^(-(d : ℝ)-1)) := by
  have hd0 : 0 < d := by omega
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨η,hη,ρ,hρ,hbound⟩ := lazyLatticeTransition_gaussian_tilt_error he he' hd0
  let κ := min η (1/8)
  let a := (1-e)/(2*d)
  let b := (d : ℝ)/2
  let D := (2*Real.pi)^d
  let C := (2*Real.pi)⁻¹^d
  let E := (2*Real.pi/a)^b
  have hκ : 0 < κ := lt_min hη (by norm_num)
  have hκη : κ ≤ η := min_le_left _ _
  have hκ' : κ ≤ 1/8 := min_le_right _ _
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : a ≤ 1/2 := by
    dsimp [a]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [he.le]
  let T := (8*Real.pi/a)^b
  let H := 6*a*T*(1+128/a^2)
  have hH : 0 < H := by dsimp [H, T]; positivity
  let q := max ρ (1/2)
  have hq : 0 < q := (by norm_num : (0 : ℝ) < 1/2).trans_le (le_max_right _ _)
  have hq' : q < 1 := max_lt hρ.2 (by norm_num)
  obtain ⟨B,hB,hBnd⟩ := exp_neg_mul_le_rpow (p := (d : ℝ)+1) (neg_pos.mpr (Real.log_neg hq hq'))
  obtain ⟨F,hF,hFnd⟩ := exp_neg_mul_le_rpow (p := (d : ℝ)+1) (show 0 < a/48 by positivity)
  let J := D*B+E*F
  have hJ : 0 < J := by dsimp [J, D, E]; positivity
  refine ⟨C*(H+J), by dsimp [C]; positivity, κ/2, by positivity, ?_⟩
  intro n hn x y
  dsimp only
  intro hsN hNs
  let N := (n : ℝ)
  let s := latticeDistance x y
  let z (i : Fin d) := (((x-y) i : ℤ) : ℝ)
  let r := s^2/N
  let h (i : Fin d) := -(κ/N)*z i
  let u := ∑ i, h i^2
  let σ := ∑ i, h i*z i
  let t := a*N/4
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < n by omega)
  have hN1 : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ n by omega)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsum : ∑ i, z i^2 = s^2 := by
    unfold s latticeDistance
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [z, Pi.sub_apply, Int.cast_sub]
  have hzi (i : Fin d) : |z i| ≤ s := by
    have hz : z i^2 ≤ s^2 := hsum ▸ single_le_sum (f := fun j => z j^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
    rw [← sq_abs] at hz
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hs hz
  have hr : 1 ≤ r := (le_div_iff₀ hN).mpr (by simpa only [one_mul] using hNs)
  have hσ : σ = -(κ*r) := by
    simp only [σ, h, mul_assoc, ← sq, ← mul_sum, hsum]
    dsimp [r]
    ring
  have hu' : u = κ^2*s^2/N^2 := by
    simp only [u, h, mul_pow, neg_sq, div_pow, ← mul_sum, hsum]
    ring
  have huN : u*N = κ^2*r := by rw [hu']; dsimp [r]; field_simp
  have huR : u = κ^2*r/N := (eq_div_iff hN.ne').mpr huN
  have hh (i : Fin d) : |h i| ≤ η := by
    rw [show h i = -(κ/N)*z i from rfl, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    calc
      _ ≤ κ/N*N := mul_le_mul_of_nonneg_left ((hzi i).trans hsN) (by positivity)
      _ = κ := div_mul_cancel₀ _ hN.ne'
      _ ≤ η := hκη
  have hu0 : 0 ≤ u := sum_nonneg fun _ _ => sq_nonneg _
  have hrN : r ≤ N := by
    apply (div_le_iff₀ hN).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr (show s ≤ N from hsN)) (add_nonneg hs hN.le)]
  have hκ2 : κ^2 ≤ 1/64 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hκ') (show 0 ≤ κ+1/8 by positivity)]
  have huSmall : u ≤ 1/24 := by
    rw [huR, div_le_iff₀ hN]
    nlinarith only [mul_le_mul_of_nonneg_right hκ2 (show 0 ≤ r by linarith),
      mul_le_mul_of_nonneg_left hrN (show 0 ≤ (1/64 : ℝ) by norm_num), hN]
  have hexp : σ+2*a*u*N ≤ -(κ/2*r) := by
    rw [hσ, show 2*a*u*N = 2*a*(u*N) by ring, huN]
    have hκa : 2*a*κ ≤ 1/2 := by nlinarith only [mul_le_mul_of_nonneg_right ha' hκ.le, hκ']
    nlinarith only [mul_le_mul_of_nonneg_right hκa (show 0 ≤ κ*r by positivity)]
  have hexp' : σ+a*N*u-a*N/48 ≤ -(a*N/48) := by
    nlinarith only [hexp, show 0 ≤ a*u*N by positivity, show 0 ≤ κ/2*r by positivity]
  have hρB : ρ^n ≤ B*N^(-(d : ℝ)-1) := by
    apply (pow_le_pow_left₀ hρ.1 (show ρ ≤ q from le_max_left _ _) n).trans
    have hB' := hBnd N hN1
    rw [show -(-Real.log q*N) = (n : ℝ)*Real.log q by dsimp [N]; ring,
      Real.exp_natCast_mul, Real.exp_log hq, show -((d : ℝ)+1) = -(d : ℝ)-1 by ring] at hB'
    exact hB'
  have hexpF : Real.exp (-(a*N/48)) ≤ F*N^(-(d : ℝ)-1) := by
    simpa only [show a*N/48 = (a/48)*N by ring, show -((d : ℝ)+1) = -(d : ℝ)-1 by ring]
      using hFnd N hN1
  have hscale : (Real.pi/(t/2))^b = T*N^(-b) := by
    rw [show Real.pi/(t/2) = (8*Real.pi/a)*(1/N) by dsimp [t]; field_simp; ring,
      Real.mul_rpow (by positivity) (by positivity), one_div, Real.inv_rpow hN.le, ← Real.rpow_neg hN.le]
  have htPow : 8/t^2 = (128/a^2)/N^2 := by dsimp [t]; field_simp; ring
  have hsize : u^2+8/t^2 ≤ (1+128/a^2)*r^2/N^2 := by
    rw [huR, htPow, div_pow, mul_pow, ← add_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg N)
    have hh : (κ^2)^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (sq_nonneg κ) (hκ2.trans (by norm_num : (1/64 : ℝ) ≤ 1)) 2
    have hr2 : (1 : ℝ) ≤ r^2 := by nlinarith
    rw [add_mul, one_mul]
    exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (sq_nonneg r))
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr2 (show 0 ≤ 128/a^2 by positivity))
  have hpow : r^2 ≤ r^(((d+3 : ℕ) : ℝ)/2) := by
    rw [← Real.rpow_two]
    apply Real.rpow_le_rpow_of_exponent_le hr
    push_cast
    linarith
  have hnear : Real.exp σ * (6*a*N*(u^2+8/t^2)*Real.exp (2*a*u*N)*(Real.pi/(t/2))^b) ≤
      H*(r^(((d+3 : ℕ) : ℝ)/2)*N^(-(b+1))*Real.exp (-(κ/2*r))) := by
    rw [hscale]
    calc
      _ = (6*a*N*(u^2+8/t^2)*(T*N^(-b))) * Real.exp (σ+2*a*u*N) := by rw [Real.exp_add]; ring
      _ ≤ (6*a*N*((1+128/a^2)*r^2/N^2)*(T*N^(-b))) * Real.exp (-(κ/2*r)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize (by positivity))
          (by dsimp [T]; positivity)) (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by dsimp [T]; positivity)
      _ = H*(r^2*N^(-(b+1))*Real.exp (-(κ/2*r))) := by
        rw [show -(b+1) = -b+(-1) by ring, Real.rpow_add hN, Real.rpow_neg_one]
        dsimp [H]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by positivity))
          (Real.exp_pos _).le) hH.le
  have hfar₁ : Real.exp σ * (D*ρ^n) ≤ (D*B)*N^(-(d : ℝ)-1) := by
    have hσ0 : σ ≤ 0 := by rw [hσ]; nlinarith only [mul_nonneg hκ.le (show 0 ≤ r by linarith)]
    calc
      _ ≤ 1 * (D*ρ^n) := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hσ0) (mul_nonneg (by dsimp [D]; positivity) (pow_nonneg hρ.1 _))
      _ ≤ _ := by rw [one_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hρB (by dsimp [D]; positivity)
  have hfar₂ : Real.exp σ * (Real.exp (a*N*u-a*N/48)*(2*Real.pi/(a*N))^b) ≤
      (E*F)*N^(-(d : ℝ)-1) := by
    have hE : (2*Real.pi/(a*N))^b ≤ E := by
      apply Real.rpow_le_rpow (by positivity) _ (by dsimp [b]; positivity)
      exact div_le_div_of_nonneg_left (by positivity) ha
        (by simpa using mul_le_mul_of_nonneg_left hN1 ha.le)
    rw [← mul_assoc, ← Real.exp_add, ← add_sub_assoc]
    calc
      _ ≤ Real.exp (-(a*N/48))*E := mul_le_mul (Real.exp_le_exp.mpr hexp') hE
        (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
      _ ≤ (F*N^(-(d : ℝ)-1))*E := mul_le_mul_of_nonneg_right hexpF (by dsimp [E]; positivity)
      _ = _ := by ring
  have hmain := hbound n hn x y h hh huSmall
  change |lazyLatticeTransition e n x y - C*(Real.pi/(a*N))^b*
    Real.exp (-(∑ i, z i^2)/(4*(a*N)))| ≤ C*Real.exp σ*
      (6*a*N*(u^2+8/t^2)*Real.exp (2*a*u*N)*(Real.pi/(t/2))^b +
        D*ρ^n + Real.exp (a*N*u-a*N/48)*(2*Real.pi/(a*N))^b) at hmain
  rw [hsum] at hmain
  apply hmain.trans
  change C*Real.exp σ * (_ + D*ρ^n + _) ≤ C*(H+J) *
    (r^(((d+3 : ℕ) : ℝ)/2)*N^(-(b+1))*Real.exp (-(κ/2*s^2/N)) + N^(-(d : ℝ)-1))
  rw [show κ/2*s^2/N = κ/2*r by dsimp [r]; ring, mul_assoc C (Real.exp σ), mul_assoc C (H+J)]
  apply mul_le_mul_of_nonneg_left _ (by dsimp [C]; positivity)
  rw [mul_add (Real.exp σ), mul_add (Real.exp σ)]
  have h0 := add_le_add (add_le_add hnear hfar₁) hfar₂
  apply h0.trans
  dsimp [J]
  nlinarith only [mul_nonneg hH.le (show 0 ≤ N^(-(d : ℝ)-1) by positivity),
    mul_nonneg (show 0 ≤ D*B+E*F by dsimp [D,E]; positivity)
      (show 0 ≤ r^(((d+3 : ℕ) : ℝ)/2)*N^(-(b+1))*Real.exp (-(κ/2*r)) by positivity)]

end ZeroAverageGFF
