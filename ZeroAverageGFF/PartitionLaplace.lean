module
public import ZeroAverageGFF.PointProcessOccupancy
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Quantitative comparison of partition and Poisson Laplace tests -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Finset Set
open scoped Topology

namespace ZeroAverageGFF

/-- The expected excess of a Poisson count over its occupancy indicator. -/
def poissonOccupancyRemainder (r : ℝ) : ℝ := r - (1 - Real.exp (-r))

theorem poissonOccupancyRemainder_nonneg (r : ℝ) : 0 ≤ poissonOccupancyRemainder r := by
  unfold poissonOccupancyRemainder
  linarith only [Real.one_sub_le_exp_neg r]

private theorem poissonOccupancyRemainder_deriv (x : ℝ) :
    HasDerivAt poissonOccupancyRemainder (1 - Real.exp (-x)) x := by
  have h := (hasDerivAt_id x).sub ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x).neg.exp)
  convert h using 1
  · rfl
  · simp [Pi.neg_apply]

theorem poissonOccupancyRemainder_mono : MonotoneOn poissonOccupancyRemainder (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact fun x _ => (poissonOccupancyRemainder_deriv x).continuousAt.continuousWithinAt
  · exact fun x _ => (poissonOccupancyRemainder_deriv x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(poissonOccupancyRemainder_deriv x).deriv]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (interior_subset hx)))

theorem poissonOccupancyRemainder_le_sq_half {r : ℝ} (hr : 0 ≤ r) :
    poissonOccupancyRemainder r ≤ r^2/2 := by
  let f (x : ℝ) := x^2/2-poissonOccupancyRemainder x
  have hd (x : ℝ) : HasDerivAt f (poissonOccupancyRemainder x) x := by
    have h := (((hasDerivAt_id x).pow 2).div_const 2).sub (poissonOccupancyRemainder_deriv x)
    convert h using 1
    · rfl
    · simp [poissonOccupancyRemainder]
  have hm : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hd x).deriv]
      exact poissonOccupancyRemainder_nonneg x
  have h := hm (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hr hr
  simpa [f, poissonOccupancyRemainder] using h

/-- The Laplace factor for occupation of one cell approximates its
Poisson count factor to within the expected excess count. -/
theorem poisson_occupancy_factor_error {r w : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w) :
    |Real.exp (-w) + (1-Real.exp (-w))*Real.exp (-r) -
      Real.exp (-(r*(1-Real.exp (-w))))| ≤ poissonOccupancyRemainder r := by
  let q := 1-Real.exp (-w)
  have hq : 0 ≤ q := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw))
  have hq' : q ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  have hrq : 0 ≤ r*q := mul_nonneg hr hq
  have hqr : r*q ≤ r := mul_le_of_le_one_right hr hq'
  have hm := poissonOccupancyRemainder_mono (show r*q ∈ Set.Ici 0 from hrq) hr hqr
  have h₁ := poissonOccupancyRemainder_nonneg (r*q)
  have h₂ := poissonOccupancyRemainder_nonneg r
  have h₃ : q * poissonOccupancyRemainder r ≤ poissonOccupancyRemainder r :=
    mul_le_of_le_one_left h₂ hq'
  have he : Real.exp (-w) + q*Real.exp (-r) - Real.exp (-(r*q)) =
      q*poissonOccupancyRemainder r - poissonOccupancyRemainder (r*q) := by
    dsimp [poissonOccupancyRemainder,q]
    ring
  change |_ + q*_ - Real.exp (-(r*q))| ≤ _
  rw [he, abs_le]
  constructor <;> linarith only [hm,h₁,h₃,mul_nonneg hq h₂]

private theorem abs_prod_sub_prod_le_sum {J : Type} (F : Finset J) (f g : J → ℝ)
    (hf : ∀ j ∈ F, 0 ≤ f j ∧ f j ≤ 1) (hg : ∀ j ∈ F, 0 ≤ g j ∧ g j ≤ 1) :
    |(∏ j ∈ F, f j) - (∏ j ∈ F, g j)| ≤ ∑ j ∈ F, |f j-g j| := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert i F hi ih =>
    have hf' j (hj : j ∈ F) := hf j (Finset.mem_insert_of_mem hj)
    have hg' j (hj : j ∈ F) := hg j (Finset.mem_insert_of_mem hj)
    have hf0 := (hf i (Finset.mem_insert_self _ _)).1
    have hf1 := (hf i (Finset.mem_insert_self _ _)).2
    have hg0 : 0 ≤ ∏ j ∈ F, g j := Finset.prod_nonneg fun j hj => (hg' j hj).1
    have hg1 : ∏ j ∈ F, g j ≤ 1 :=
      Finset.prod_le_one₀ (fun j hj => (hg' j hj).1) (fun j hj => (hg' j hj).2)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    rw [show f i*(∏ j ∈ F, f j)-g i*(∏ j ∈ F, g j) =
      (f i-g i)*(∏ j ∈ F, g j)+f i*((∏ j ∈ F, f j)-(∏ j ∈ F, g j)) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hf0, abs_of_nonneg hg0]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hg1)
      ((mul_le_of_le_one_left (abs_nonneg _) hf1).trans (ih hf' hg'))

/-- Uniform bound on the finite occupancy product versus the
exponential of the Poisson partition integral. -/
theorem poisson_partition_product_error {J : Type} (F : Finset J) (r w : J → ℝ)
    (hr : ∀ j ∈ F, 0 ≤ r j) (hw : ∀ j ∈ F, 0 ≤ w j) :
    |(∏ j ∈ F, (Real.exp (-w j)+(1-Real.exp (-w j))*Real.exp (-r j))) -
      Real.exp (-(∑ j ∈ F, r j*(1-Real.exp (-w j))))| ≤
      ∑ j ∈ F, poissonOccupancyRemainder (r j) := by
  let f (j : J) := Real.exp (-w j)+(1-Real.exp (-w j))*Real.exp (-r j)
  let g (j : J) := Real.exp (-(r j*(1-Real.exp (-w j))))
  have hq (j) (hj : j ∈ F) : 0 ≤ 1-Real.exp (-w j) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hw j hj)))
  have hf (j) (hj : j ∈ F) : 0 ≤ f j ∧ f j ≤ 1 := by
    unfold f
    refine ⟨add_nonneg (Real.exp_pos _).le (mul_nonneg (hq j hj) (Real.exp_pos _).le), ?_⟩
    have h := mul_le_of_le_one_right (hq j hj) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hr j hj)))
    linarith only [h]
  have hg (j) (hj : j ∈ F) : 0 ≤ g j ∧ g j ≤ 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hr j hj) (hq j hj)))⟩
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact (abs_prod_sub_prod_le_sum F f g hf hg).trans
    (Finset.sum_le_sum fun j hj => poisson_occupancy_factor_error (hr j hj) (hw j hj))

/-- On a finite disjoint rectangle partition, the lattice Laplace test
agrees with the Poisson expression up to a quadratic cell-mass error. -/
theorem lattice_partition_poisson_error {d : ℕ} (hd : 3 ≤ d)
    {P : LatticeLaw d} (hP : IsGFF latticeGreen P) {J : Type} [DecidableEq J]
    (F : Finset J) (a b : J → Fin d → ℝ) (s : J → ℝ) (t : J → WithTop ℝ)
    (hst : ∀ j ∈ F, (s j : WithTop ℝ) ≤ t j)
    (hdj : (F : Set J).PairwiseDisjoint
      (fun j => cubeRectangle (a j) (b j) ×ˢ Ioc (s j : WithTop ℝ) (t j)))
    (z : ℝ) (hz : ∀ j ∈ F, z ≤ s j) (w : J → ℝ) (hw : ∀ j ∈ F, 0 ≤ w j) :
    let A (j : J) := cubeRectangle (a j) (b j) ×ˢ Ioc (s j : WithTop ℝ) (t j)
    let r (j : J) := (boxIntensity d).real (A j)
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ+ in atTop,
      |(∫ ω, Real.exp (-(∑ j ∈ F, w j * (zeta n ω).μ.real (A j))) ∂P.toMeasure) -
        Real.exp (-(∑ j ∈ F, r j*(1-Real.exp (-w j))))| ≤
        (∑ j ∈ F, (r j)^2) + ε := by
  dsimp only
  intro ε hε
  let A (j : J) := cubeRectangle (a j) (b j) ×ˢ Ioc (s j : WithTop ℝ) (t j)
  let r (j : J) := (boxIntensity d).real (A j)
  let M := ∑ j ∈ F, poissonOccupancyRemainder (r j)
  have hM : M ≤ (∑ j ∈ F, (r j)^2)/2 := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun j _ => poissonOccupancyRemainder_le_sq_half measureReal_nonneg
  have hp := poisson_partition_product_error F r w (fun _ _ => measureReal_nonneg) hw
  filter_upwards [lattice_partition_laplace_bound hd hP F a b s t hst hdj z hz w hw ε hε] with n hn
  let U := ∫ ω, Real.exp (-(∑ j ∈ F, w j * (zeta n ω).μ.real (A j))) ∂P.toMeasure
  let V := ∏ j ∈ F, (Real.exp (-w j)+(1-Real.exp (-w j))*Real.exp (-r j))
  let W := Real.exp (-(∑ j ∈ F, r j*(1-Real.exp (-w j))))
  change |U-V| ≤ M+ε at hn
  change |V-W| ≤ M at hp
  change |U-W| ≤ (∑ j ∈ F, (r j)^2)+ε
  exact (abs_sub_le U V W).trans (by linarith only [hn,hp,hM])

/-- If a partition has bounded total intensity, its quadratic error goes
to zero with its largest cell intensity. -/
theorem partition_sum_sq_le {J : Type} (F : Finset J) (r : J → ℝ)
    {δ M : ℝ} (hδ : 0 ≤ δ) (hr : ∀ j ∈ F, 0 ≤ r j ∧ r j ≤ δ)
    (hM : (∑ j ∈ F, r j) ≤ M) : (∑ j ∈ F, (r j)^2) ≤ δ*M := by
  calc
    (∑ j ∈ F, (r j)^2) ≤ ∑ j ∈ F, δ*r j :=
      Finset.sum_le_sum fun j hj => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hr j hj).2 (hr j hj).1
    _ = δ*(∑ j ∈ F, r j) := (Finset.mul_sum ..).symm
    _ ≤ δ*M := mul_le_mul_of_nonneg_left hM hδ

/-- The Laplace transform is nonexpanding on nonnegative real arguments. -/
theorem abs_exp_neg_sub_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x-y| := by
  have ordered {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      |Real.exp (-a) - Real.exp (-b)| ≤ |a-b| := by
    have he : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (neg_le_neg hab)
    rw [abs_of_nonneg (sub_nonneg.mpr he), abs_of_nonpos (sub_nonpos.mpr hab)]
    have hfactor : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b-a)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hlower := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (b-a))
      (Real.exp_pos (-a)).le
    have hupper := mul_le_of_le_one_left (sub_nonneg.mpr hab)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
    rw [hfactor]
    linarith only [hlower, hupper]
  rcases le_total x y with h | h
  · exact ordered hx h
  · rw [abs_sub_comm (Real.exp (-x)), abs_sub_comm x]
    exact ordered hy h

/-- An integrated absolute approximation of nonnegative inputs controls
the corresponding integrated Laplace tests. -/
theorem integral_laplace_error_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₀ : 0 ≤ᵐ[μ] f) (hg₀ : 0 ≤ᵐ[μ] g) :
    |(∫ ω, Real.exp (-f ω) ∂μ) - (∫ ω, Real.exp (-g ω) ∂μ)| ≤
      ∫ ω, |f ω - g ω| ∂μ := by
  have hexp {k : Ω → ℝ} (hk : Integrable k μ) (hk₀ : 0 ≤ᵐ[μ] k) :
      Integrable (fun ω => Real.exp (-k ω)) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable hk.aestronglyMeasurable.neg) ?_
    filter_upwards [hk₀] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hω)
  rw [← integral_sub (hexp hf hf₀) (hexp hg hg₀)]
  have h := (hexp hf hf₀).sub (hexp hg hg₀)
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae h.abs (hf.sub hg).abs
  filter_upwards [hf₀, hg₀] with ω h₁ h₂
  exact abs_exp_neg_sub_exp_neg_le h₁ h₂

/-- A continuous-test Laplace limit follows from rectangle approximations
with vanishing mass, discretization, and integral errors. The three errors
are required at the same mesh size. -/
theorem lattice_laplace_of_partition_approximations {d : ℕ} (hd : 3 ≤ d)
    {P : LatticeLaw d} (hP : IsGFF latticeGreen P)
    (U : ℕ+ → ℝ) (W : ℝ) (M : ℝ) (hM : 0 ≤ M)
    (approx : ∀ δ > (0 : ℝ), ∃ (J : Type) (_ : DecidableEq J)
      (F : Finset J) (a b : J → Fin d → ℝ) (s : J → ℝ) (t : J → WithTop ℝ)
      (z : ℝ) (w : J → ℝ),
      let A (j : J) := cubeRectangle (a j) (b j) ×ˢ Ioc (s j : WithTop ℝ) (t j)
      let r (j : J) := (boxIntensity d).real (A j)
      (∀ j ∈ F, (s j : WithTop ℝ) ≤ t j) ∧ (F : Set J).PairwiseDisjoint A ∧
      (∀ j ∈ F, z ≤ s j) ∧ (∀ j ∈ F, 0 ≤ w j) ∧
      (∀ j ∈ F, r j ≤ δ) ∧ (∑ j ∈ F, r j) ≤ M ∧
      |Real.exp (-(∑ j ∈ F, r j*(1-Real.exp (-w j)))) - W| ≤ δ ∧
      ∀ᶠ n in atTop, |U n -
        (∫ ω, Real.exp (-(∑ j ∈ F, w j * (zeta n ω).μ.real (A j))) ∂P.toMeasure)| ≤ δ) :
    Tendsto U atTop (𝓝 W) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (M+4)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hδε : δ*M + 4*δ = ε := by
    dsimp [δ]
    field_simp
  obtain ⟨J, inst, F, a, b, s, t, z, w, hst, hdj, hz, hw, hmax, hsum, hW, hU⟩ :=
    approx δ hδ
  let _ := inst
  let A (j : J) := cubeRectangle (a j) (b j) ×ˢ Ioc (s j : WithTop ℝ) (t j)
  let r (j : J) := (boxIntensity d).real (A j)
  have hsq := partition_sum_sq_le F r hδ.le
    (fun j hj => ⟨measureReal_nonneg, hmax j hj⟩) hsum
  filter_upwards [hU, lattice_partition_poisson_error hd hP F a b s t hst hdj z hz w hw δ hδ]
    with n hn hp
  let V := ∫ ω, Real.exp (-(∑ j ∈ F, w j * (zeta n ω).μ.real (A j))) ∂P.toMeasure
  let Q := Real.exp (-(∑ j ∈ F, r j*(1-Real.exp (-w j))))
  change |U n - V| ≤ δ at hn
  change |V - Q| ≤ (∑ j ∈ F, (r j)^2)+δ at hp
  change |Q-W| ≤ δ at hW
  rw [Real.dist_eq]
  have h := (abs_sub_le (U n) V W).trans
    (add_le_add_right (abs_sub_le V Q W) _)
  linarith only [h, hn, hp, hW, hsq, hδε, hδ]

end ZeroAverageGFF
