module
public import ZeroAverageGFF.LatticeDecay
public import ZeroAverageGFF.LatticeFourier

/-! # Summing the transition errors in the lattice Green expansion -/

@[expose] public section
noncomputable section
open Finset

namespace ZeroAverageGFF

private theorem gaussian_normalization (d : ℕ) {a N : ℝ} (ha : 0 < a) (hN : 0 < N) :
    (2*Real.pi)⁻¹^d * (Real.pi/(a*N))^((d : ℝ)/2) =
      (1/(4*Real.pi*a))^((d : ℝ)/2) * N^(-(d : ℝ)/2) := by
  let b := (d : ℝ)/2
  have hπ : 0 < 2*Real.pi := by positivity
  have hh : ((2*Real.pi)⁻¹)^d = (((2*Real.pi)^2)⁻¹)^b := by
    rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_two,
      ← Real.rpow_mul hπ.le, show (2 : ℝ)*b = d by dsimp [b]; ring]
  rw [show -(d : ℝ)/2 = -b by dsimp [b]; ring]
  rw [hh, ← Real.mul_rpow (by positivity) (by positivity),
    show ((2*Real.pi)^2)⁻¹ * (Real.pi/(a*N)) = (1/(4*Real.pi*a))*N⁻¹ by
      field_simp [Real.pi_ne_zero, ha.ne', hN.ne']; ring,
    Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hN.le, Real.rpow_neg hN.le]

private theorem summable_positive_time_profile (k : ℕ) {b r : ℝ} (hb : 1 < b) (hr : 0 ≤ r) :
    Summable (fun j : ℕ => (k+j+1 : ℝ)^(-b)*Real.exp (-r/(k+j+1 : ℝ))) := by
  have hm : Summable (fun j : ℕ => (k+j+1 : ℝ)^(-b)) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] using
      (summable_nat_add_iff (k+1)).mpr (Real.summable_nat_rpow.mpr (show -b < -1 by linarith))
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hm
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (by positivity)))

/-- The short, intermediate and long time ranges give the summed comparison
in Lawler–Limic (4.11). -/
theorem lazyLatticeGaussianComparison {e : ℝ} (he : 0 < e) (he' : e < 1) :
    LazyLatticeGaussianComparison e := by
  intro d hd
  have hd0 : 0 < d := by omega
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let a := (1-e)/(2*d)
  let b := (d : ℝ)/2
  let p := ((d : ℝ)/(2*Real.pi*(1-e)))^b
  let c₀ := b/(1-e)
  let k := d+3
  let β := ((d : ℝ)+2+k)/2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 1 < b := by dsimp [b]; linarith
  have hβ : 1 < β := by dsimp [β, k]; push_cast; linarith
  have hp : 0 < p := by dsimp [p]; positivity
  have hc₀ : 1 ≤ c₀ := by
    dsimp [c₀]
    apply (le_div_iff₀ (sub_pos.mpr he')).mpr
    linarith [he.le]
  obtain ⟨A,hA,c,hc,hmid⟩ := lazyLatticeTransition_gaussian_intermediate he he' hd
  obtain ⟨B,hB,hlong⟩ := lazyLatticeTransition_gaussian_error_rate he he' hd0
  let C₀ := 2*((2*(d : ℝ))^(d+1)*((d+1).factorial : ℝ))
  let C₁ := (2 : ℝ)^b*(6144*(2 : ℝ)^(b-1)*Real.Gamma (b-1))
  let C₂ := (2 : ℝ)^β*(1/c)^(β-1)*Real.Gamma (β-1)+(2 : ℝ)^d/d
  let C₃ := (2 : ℝ)^b/b
  have hC₁ : 0 ≤ C₁ := mul_nonneg (by positivity)
    (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by linarith)).le)
  have hC₂ : 0 ≤ C₂ := add_nonneg
    (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by linarith)).le) (by positivity)
  refine ⟨2, C₀+p*C₁+A*C₂+B*C₃, by dsimp [C₀,C₃]; positivity, ?_⟩
  intro z hs₀ hz
  dsimp only
  let s := latticeDistance 0 z
  have hs : 2 ≤ s := by simpa using hs₀
  have hs' : 0 < s := by linarith
  let m := ⌈s⌉₊-1
  let M := ⌊s^2⌋₊
  have hceil : (⌈s⌉₊ : ℝ) < s+1 := Nat.ceil_lt_add_one (by positivity)
  have hsc : s ≤ (⌈s⌉₊ : ℝ) := Nat.le_ceil _
  have hc2 : 2 ≤ ⌈s⌉₊ := by exact_mod_cast hs.trans hsc
  have hm : 0 < m := by dsimp [m]; omega
  have hc' : m+1 = ⌈s⌉₊ := by dsimp [m]; omega
  have hm' : (m : ℝ) = (⌈s⌉₊ : ℝ)-1 := by
    have hh : (m : ℝ)+1 = (⌈s⌉₊ : ℝ) := by exact_mod_cast hc'
    linarith
  have hcut : s/2 ≤ (m : ℝ) := by rw [hm']; linarith
  have hMs : (M : ℝ) ≤ s^2 := Nat.floor_le (by positivity)
  have hMs' : s^2 < (M : ℝ)+1 := Nat.lt_floor_add_one _
  have hM : 0 < M := by
    have h : s^2/2 ≤ (M : ℝ) := by nlinarith
    exact_mod_cast (show (0 : ℝ) < M by nlinarith)
  have hMs₂ : s^2/2 ≤ (M : ℝ) := by nlinarith
  let T (n : ℕ) := lazyLatticeTransition e n 0 z
  let G (n : ℕ) := p * (n : ℝ)^(-b) * Real.exp (-(c₀*s^2)/(n : ℝ))
  let g (j : ℕ) := G (j+1)
  let f (j : ℕ) := T (j+1)
  let err (j : ℕ) := f j - g j
  have hnorm (n : ℕ) (hn : 0 < n) :
      (2*Real.pi)⁻¹^d*(Real.pi/(a*(n : ℝ)))^b*Real.exp (-s^2/(4*(a*(n : ℝ)))) = G n := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [gaussian_normalization d ha hn']
    have hp' : (1/(4*Real.pi*a))^b = p := by
      unfold p
      congr 1
      unfold a
      field_simp
      ring
    have heq : -s^2/(4*(a*(n : ℝ))) = -(c₀*s^2)/(n : ℝ) := by
      unfold c₀ a b
      field_simp
      ring
    rw [hp', heq, show -(d : ℝ)/2 = -b by dsimp [b]; ring]
  have hshortT : (∑ j ∈ range m, f j) ≤ C₀/s^d := by
    have h := lazyLatticeTransition_short_sum_of_cutoff he.le he'.le hd0 (m+1)
      (x := 0) (y := z) (Ne.symm hz) (by rw [hc']; linarith)
      (fun j hj => by
        have hj' : j ≤ m := by omega
        have : (j : ℝ) ≤ m := by exact_mod_cast hj'
        rw [hm'] at this
        linarith)
    rw [sum_range_succ', show lazyLatticeTransition e 0 0 z = 0 by
      change (if (0 : Lattice d) = z then (1 : ℝ) else 0) = _
      rw [ite_eq_right (Ne.symm hz)], add_zero] at h
    simpa only [f, T, C₀, s, mul_div_assoc] using h
  have hshortG : (∑ j ∈ range m, g j) ≤ p*C₁/s^d := by
    have hroot : s ≤ Real.sqrt (c₀*s^2) := by
      calc
        s = Real.sqrt (s^2) := (Real.sqrt_sq hs'.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith only [mul_le_mul_of_nonneg_right hc₀ (sq_nonneg s)])
    have hh : (⌈s⌉₊ : ℝ) ≤ 2*Real.sqrt (c₀*s^2) := by linarith
    have h := green_profile_short_sum_rate hb (show 0 < c₀*s^2 by positivity) hh
    rw [← hc', Nat.add_sub_cancel] at h
    have hnorm' : (1/(c₀*s^2))^(b+1) ≤ 1/s^d := by
      have hs2 : 0 < s^2 := by positivity
      have hc1 : (1/(c₀*s^2)) ≤ 1/s^2 := div_le_div_of_nonneg_left zero_le_one hs2
        (by simpa using mul_le_mul_of_nonneg_right hc₀ (sq_nonneg s))
      refine (Real.rpow_le_rpow (by positivity) hc1 (by positivity)).trans ?_
      rw [one_div (s^2), Real.inv_rpow hs2.le, ← Real.rpow_two, ← Real.rpow_mul hs'.le,
        show (2 : ℝ)*(b+1) = (d : ℝ)+2 by dsimp [b]; ring, Real.rpow_add hs',
        Real.rpow_natCast, Real.rpow_two, one_div]
      exact inv_anti₀ (by positivity) (le_mul_of_one_le_right (by positivity) (by nlinarith))
    calc
      _ = p * (∑ j ∈ range m, ((j : ℝ)+1)^(-b)*Real.exp (-(c₀*s^2)/((j : ℝ)+1))) := by
        simp only [g, G, Nat.cast_add, Nat.cast_one, mul_sum, mul_assoc]
      _ ≤ p * (C₁*(1/(c₀*s^2))^(b+1)) := mul_le_mul_of_nonneg_left h hp.le
      _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm' hC₁) hp.le).trans_eq (by ring)
  have hshort : |∑ j ∈ range m, err j| ≤ (C₀+p*C₁)/s^d := by
    unfold err
    rw [sum_sub_distrib, add_div, mul_div_assoc p]
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (sum_nonneg fun j _ => lazyLatticeTransition_nonneg he.le he'.le _ _ _),
      abs_of_nonneg (sum_nonneg fun j _ => by dsimp [g, G]; positivity)]
    simpa only [mul_div_assoc] using add_le_add hshortT hshortG
  let U (j : ℕ) := s^k*(m+j+1 : ℝ)^(-β)*Real.exp (-(c*s^2)/(m+j+1 : ℝ)) +
    (m+j+1 : ℝ)^(-(d : ℝ)-1)
  let V (j : ℕ) := (M+j+1 : ℝ)^(-b-1)
  have hU₀ (j : ℕ) : 0 ≤ U j := by dsimp [U]; positivity
  have hV₀ (j : ℕ) : 0 ≤ V j := by dsimp [V]; positivity
  have hUi : Summable U := by
    have h1 := (summable_positive_time_profile m hβ (show 0 ≤ c*s^2 by positivity)).mul_left (s^k)
    have h2 : Summable (fun j : ℕ => (m+j+1 : ℝ)^(-(d : ℝ)-1)) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] using
        (summable_nat_add_iff (m+1)).mpr (Real.summable_nat_rpow.mpr (show -(d : ℝ)-1 < -1 by linarith))
    simpa only [U, mul_assoc] using h1.add h2
  have hVi : Summable V := by
    simpa only [V, Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] using
      (summable_nat_add_iff (M+1)).mpr (Real.summable_nat_rpow.mpr (show -b-1 < -1 by linarith))
  have hU : (∑' j : ℕ, U j) ≤ C₂/s^d := green_intermediate_error_tsum_le hd0 hc hs' hm hcut
  have hV : (∑' j : ℕ, V j) ≤ C₃/s^d := by
    have hpw : (M : ℝ)^(-b) ≤ (2 : ℝ)^b/s^d := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < s^2/2) hMs₂ (by linarith)).trans_eq ?_
      rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by norm_num), inv_div,
        ← Real.rpow_two, ← Real.rpow_mul hs'.le, show (2 : ℝ)*b = d by dsimp [b]; ring, Real.rpow_natCast]
    exact (show (∑' j : ℕ, V j) ≤ (M : ℝ)^(-b)/b by
      simpa only [V, add_comm (M : ℝ)] using tsum_power_tail_le (show 0 < b by linarith) hM).trans
        ((div_le_div_of_nonneg_right hpw (by linarith)).trans_eq (by dsimp [C₃]; ring))
  have hmid' (j : ℕ) (hj : j+m < M) : |err (j+m)| ≤ A*U j := by
    have hn : 2 ≤ j+m+1 := by omega
    have hn' : ((j+m+1 : ℕ) : ℝ) ≤ s^2 :=
      (Nat.cast_le.mpr (show j+m+1 ≤ M by omega)).trans hMs
    have hn'' : s ≤ ((j+m+1 : ℕ) : ℝ) :=
      hsc.trans (Nat.cast_le.mpr (show ⌈s⌉₊ ≤ j+m+1 by omega))
    have hh := hmid (j+m+1) hn 0 z hn'' hn'
    change |T (j+m+1) - _| ≤ A *
      ((s^2/((j+m+1 : ℕ) : ℝ))^((k : ℝ)/2) * ((j+m+1 : ℕ) : ℝ)^(-(b+1)) *
        Real.exp (-(c*s^2/((j+m+1 : ℕ) : ℝ))) + ((j+m+1 : ℕ) : ℝ)^(-(d : ℝ)-1)) at hh
    rw [hnorm _ (by omega)] at hh
    have heq : (s^2/(j+m+1 : ℝ))^((k : ℝ)/2)*(j+m+1 : ℝ)^(-(b+1)) =
        s^k*(j+m+1 : ℝ)^(-β) := by
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_two, ← Real.rpow_mul hs'.le,
        show (2 : ℝ)*((k : ℝ)/2) = k by ring, Real.rpow_natCast, div_eq_mul_inv,
        ← Real.rpow_neg (by positivity), mul_assoc, ← Real.rpow_add (by positivity),
        show -((k : ℝ)/2)+-(b+1) = -β by dsimp [b, β]; ring]
    simp only [Nat.cast_add, Nat.cast_one] at hh
    rw [heq] at hh
    simpa only [neg_div, U, err, f, g, Nat.cast_add, Nat.cast_one, add_comm (m : ℝ)] using hh
  have hlong' (j : ℕ) (hj : M ≤ j+m) : |err (j+m)| ≤ B*V (j+m-M) := by
    have hh := hlong (j+m+1) (by omega : 2 ≤ j+m+1) 0 z
    dsimp only at hh
    have hzsq : (∑ i : Fin d, (((0 : Lattice d)-z) i : ℂ).re^2) = s^2 := by
      unfold s latticeDistance
      rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
      simp
    have hzsq' : (∑ i : Fin d, (((0 : Lattice d)-z) i : ℝ)^2) = s^2 := by
      simpa only [Complex.intCast_re] using hzsq
    rw [hzsq', hnorm _ (by omega)] at hh
    change |err (j+m)| ≤ _ at hh
    have hcast : (M : ℝ) + ((j+m-M : ℕ) : ℝ) = (j : ℝ)+m := by
      exact_mod_cast (show M+(j+m-M) = j+m by omega)
    simpa only [V, hcast, Nat.cast_add, Nat.cast_one, show -((d : ℝ)/2+1) = -b-1 by dsimp [b]; ring] using hh
  have hsTail : (∑' j : ℕ, |err (j+m)|) ≤ (A*C₂+B*C₃)/s^d := by
    let L := M-m
    have hmM : m ≤ M := by
      have hm'': (m : ℝ) ≤ s := by rw [hm']; linarith
      have h : (m : ℝ) ≤ s^2 := hm''.trans (by nlinarith)
      exact (Nat.le_floor_iff (by positivity)).mpr h
    have ht (j : ℕ) : |err (j+m)| ≤ A*U j + (if L ≤ j then B*V (j-L) else 0) := by
      by_cases hj : j+m < M
      · exact (hmid' j hj).trans (le_add_of_nonneg_right (by split <;> positivity))
      · rw [ite_eq_left (by dsimp [L]; omega), show j-L = j+m-M by dsimp [L]; omega]
        exact (hlong' j (by omega)).trans (le_add_of_nonneg_left (mul_nonneg hA.le (hU₀ _)))
    have hh : Summable (fun j : ℕ => if L ≤ j then B*V (j-L) else 0) := by
      apply (summable_nat_add_iff L).mp
      simpa only [Nat.le_add_left, ite_true, Nat.add_sub_cancel] using hVi.mul_left B
    have hh' : (∑' j : ℕ, if L ≤ j then B*V (j-L) else 0) = B * ∑' j : ℕ, V j := by
      rw [← hh.sum_add_tsum_nat_add L]
      simp only [Nat.le_add_left, ite_true, Nat.add_sub_cancel, tsum_mul_left]
      have hx : (∑ j ∈ range L, if L ≤ j then B*V (j-L) else 0) = 0 :=
        sum_eq_zero fun j hj => ite_eq_right (show ¬ L ≤ j from not_le.mpr (mem_range.mp hj))
      rw [hx, zero_add]
    have hi := (hUi.mul_left A).add hh
    have he' := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ht hi
    apply (he'.tsum_le_tsum ht hi).trans
    rw [(hUi.mul_left A).tsum_add hh, hh', tsum_mul_left, add_div, mul_div_assoc A, mul_div_assoc B]
    exact add_le_add (mul_le_mul_of_nonneg_left hU hA.le) (mul_le_mul_of_nonneg_left hV hB.le)
  have hf : Summable f := (summable_nat_add_iff 1).mpr (summable_lazyLatticeTransition he.le he' hd 0 z)
  have hg : Summable g := by
    simpa only [g, G, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, mul_assoc] using
      (summable_positive_time_profile 0 hb (show 0 ≤ c₀*s^2 by positivity)).mul_left p
  have he_sum : Summable err := hf.sub hg
  have hsumT : lazyLatticeGreen e 0 z = ∑' j : ℕ, f j := by
    rw [lazyLatticeGreen, (summable_lazyLatticeTransition he.le he' hd 0 z).tsum_eq_zero_add]
    change (if (0 : Lattice d) = z then (1 : ℝ) else 0) + _ = _
    rw [ite_eq_right (Ne.symm hz), zero_add]
  have hsumG : p * (∑' j : ℕ, ((j : ℝ)+1)^(-b)*Real.exp (-(c₀*s^2)/((j : ℝ)+1))) =
      ∑' j : ℕ, g j := by
    simp only [g, G, Nat.cast_add, Nat.cast_one, mul_assoc, tsum_mul_left]
  change |lazyLatticeGreen e 0 z -
    p*(∑' j : ℕ, ((j : ℝ)+1)^(-b)*Real.exp (-(c₀*s^2)/((j : ℝ)+1)))| ≤ (C₀+p*C₁+A*C₂+B*C₃)/s^d
  rw [hsumT, hsumG, ← hf.tsum_sub hg, ← he_sum.sum_add_tsum_nat_add m]
  have hnormTail : |∑' j : ℕ, err (j+m)| ≤ ∑' j : ℕ, |err (j+m)| := by
    simpa only [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm ((summable_nat_add_iff m).mpr he_sum).norm
  exact ((abs_add_le _ _).trans (add_le_add hshort (hnormTail.trans hsTail))).trans_eq (by ring)

/-- Lemma 2.4, obtained from the Gaussian Green expansion using a
holding probability of one half. -/
theorem lemma_2_4 : Lemma24 :=
  lemma_2_4_of_lazy_lattice_gaussian_comparison (e := 1/2) (by norm_num) (by norm_num)
    (lazyLatticeGaussianComparison (by norm_num) (by norm_num))

end ZeroAverageGFF
