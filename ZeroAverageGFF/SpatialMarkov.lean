module
public import ZeroAverageGFF.ExitBoundary
public import ZeroAverageGFF.HeatSemigroup
public import ZeroAverageGFF.GaussianTail
public import ZeroAverageGFF.TorusCovariance
public import ZeroAverageGFF.FiniteGaussian
public import ZeroAverageGFF.Coupling
public import Mathlib.Probability.Kernel.CondDistrib

/-! # The first-exit linear forms in the spatial Markov decomposition -/

@[expose] public section
noncomputable section
open Set Finset

namespace ZeroAverageGFF
variable {d : ℕ} {R : Type} [AddGroup R] [One R] [DecidableEq R]

/-- Mass of the exit distribution at a site. -/
def exitWeight (V : Set (Fin d → R)) (x y : Fin d → R) : ℝ :=
  atExit V x (fun z => if z = y then 1 else 0)

theorem exitWeight_nonneg (V : Set (Fin d → R)) (x y : Fin d → R) :
    0 ≤ exitWeight V x y :=
  tsum_nonneg fun k => killed_iterate_nonneg V _
    (indicator_nonneg fun _ _ => by positivity) k x

omit [DecidableEq R] in
private theorem killedIterate_finsetSum {ι : Type} (V : Set (Fin d → R)) (k : ℕ)
    (s : Finset ι) (f : ι → (Fin d → R) → ℝ) (x : Fin d → R) :
    (killedStep V)^[k] (fun z => ∑ i ∈ s, f i z) x =
      ∑ i ∈ s, (killedStep V)^[k] (f i) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have he : (killedStep V)^[k] (fun z => ∑ i ∈ s, f i z) =
        fun z => ∑ i ∈ s, (killedStep V)^[k] (f i) z := funext ih
    rw [he]
    exact killedStep_sum V s (fun i => (killedStep V)^[k] (f i)) x

/-- Exit expectations are finite linear forms when the exterior boundary
is finite. The weights may be summed over any finite superset of it. -/
theorem atExit_eq_finsetSum_exitWeight (hd : 0 < d) (V : Set (Fin d → R))
    (x : Fin d → R) (hx : x ∈ V) (B : Finset (Fin d → R))
    (hB : exteriorBoundary V ⊆ B) (f : (Fin d → R) → ℝ) :
    atExit V x f = ∑ z ∈ B, exitWeight V x z * f z := by
  classical
  let A := exteriorBoundary V
  let e := Vᶜ.indicator (fun _ : Fin d → R => (1 : ℝ))
  let δ (z : Fin d → R) := fun u => if u = z then (1 : ℝ) else 0
  have hmass : Summable (fun k => (killedStep V)^[k] e x) :=
    summable_of_sum_range_le
      (fun k => killed_iterate_nonneg V _ (indicator_nonneg fun _ _ => zero_le_one) k x)
      (exitMass_partial_le hd V x)
  have hδ (z : Fin d → R) : 0 ≤ A.indicator (δ z) := indicator_nonneg fun _ _ => by
    dsimp [δ]
    positivity
  have hle (z : Fin d → R) : A.indicator (δ z) ≤ e := by
    intro u
    by_cases hu : u ∈ A
    · have hu' : u ∈ Vᶜ := hu.1
      rw [indicator_of_mem hu, show e u = 1 from indicator_of_mem hu' _]
      dsimp [δ]
      split <;> norm_num
    · rw [indicator_of_notMem hu]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  have hs (z : Fin d → R) : Summable (fun k => (killedStep V)^[k] (A.indicator (δ z)) x) :=
    Summable.of_nonneg_of_le (fun k => killed_iterate_nonneg V _ (hδ z) k x)
      (fun k => killedIterate_mono V k (hle z) x) hmass
  have heq : A.indicator f = fun u => ∑ z ∈ B, f z * A.indicator (δ z) u := by
    funext u
    by_cases hu : u ∈ A
    · simp only [indicator_of_mem hu, δ, mul_ite, mul_one, mul_zero]
      have huB : u ∈ B := hB hu
      simp [sum_ite_eq, huB]
    · simp [indicator_of_notMem hu]
  rw [atExit_boundary_eq V x hx, heq]
  simp_rw [killedIterate_finsetSum, killedIterate_mul]
  rw [Summable.tsum_finsetSum (fun z _ => (hs z).mul_left _)]
  apply sum_congr rfl
  intro z _
  rw [tsum_mul_left, mul_comm]
  unfold exitWeight
  rw [atExit_boundary_eq V x hx]

/-- The exit distribution from a proper subset of a finite torus has
total mass one. -/
theorem torus_atExit_one {n : ℕ+} (hd : 0 < d) (V : Set (Torus d n))
    (hV : V ⊂ univ) (x : Torus d n) :
    atExit V x (fun _ => 1) = 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hh := first_exit_of_poisson_equation V x (fun _ => 1) (fun _ => 0)
    (summable_torus_exit hd V hV x) ⟨1, zero_le_one, by simp⟩ ⟨0, le_rfl, by simp⟩
    (fun z => by simp [step, ← two_mul, mul_comm (d : ℝ) 2, hd'.ne'])
  have hzero : occupation V x (fun _ => 0) = 0 := by
    unfold occupation
    rw [show V.indicator (fun _ => (0 : ℝ)) = fun _ => 0 by ext z; by_cases hz : z ∈ V <;> simp [hz]]
    have hh0 : killedStep V (fun _ => 0) = fun _ => 0 := by
      ext z
      simp [killedStep, step]
    have hi (k : ℕ) : (killedStep V)^[k] (fun _ => 0) = fun _ => 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, hh0]
    simp only [hi, tsum_zero]
  simpa only [hzero, zero_add] using hh.symm

/-- Expanding the two residuals cancels the exit terms in the Green
identity. The correction vanishes for mass-one exit distributions, or
for the lattice identity where the correction is zero. -/
theorem residual_covariance_of_exit_identity {S : Type*} (B : Finset S)
    (G : S → S → ℝ) (hG : ∀ x y, G x y = G y x)
    (w : S → S → ℝ) (x y : S) (K q : ℝ)
    (hx : G x y - (∑ z ∈ B, w x z * G z y) = K-q)
    (hb : ∀ z ∈ B, G x z - (∑ u ∈ B, w x u * G u z) = -q)
    (hm : q * ((∑ z ∈ B, w y z)-1) = 0) :
    G x y - (∑ z ∈ B, w x z * G z y) - (∑ z ∈ B, w y z * G x z) +
      (∑ z ∈ B, w y z * ∑ u ∈ B, w x u * G z u) = K := by
  have he : (∑ z ∈ B, w y z * G x z) -
      (∑ z ∈ B, w y z * ∑ u ∈ B, w x u * G z u) = (-q)*(∑ z ∈ B, w y z) := by
    rw [← sum_sub_distrib, Finset.mul_sum]
    apply sum_congr rfl
    intro z hz
    rw [← mul_sub]
    have hh : (∑ u ∈ B, w x u * G z u) = ∑ u ∈ B, w x u * G u z :=
      sum_congr rfl fun u _ => congrArg (w x u * ·) (hG z u)
    rw [hh, hb z hz, mul_comm]
  nlinarith only [hx, he, hm]


theorem killedGreen_eq_zero_of_target_notMem (V : Set (Fin d → R))
    (x y : Fin d → R) (hy : y ∉ V) : killedGreen V x y = 0 := by
  classical
  have hδ : V.indicator (fun z => if z = y then (1 : ℝ) else 0) = fun _ => 0 := by
    funext z
    by_cases hzy : z = y
    · subst z
      simp [hy]
    · simp [hzy]
  have hzero : killedStep V (fun _ => 0) = fun _ => 0 := by
    funext z
    simp [killedStep, step]
  have hi (k : ℕ) : (killedStep V)^[k] (fun _ => 0) = fun _ => 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hzero]
  simp only [killedGreen, occupation, hδ, hi, tsum_zero]

/-- The kernel obtained by subtracting the first-exit linear form in
each argument of the covariance. -/
def residualKernel {S : Type*} (B : Finset S) (G w : S → S → ℝ) (x y : S) : ℝ :=
  G x y - (∑ z ∈ B, w x z * G z y) - (∑ z ∈ B, w y z * G x z) +
    (∑ z ∈ B, w y z * ∑ u ∈ B, w x u * G z u)

/-- The deterministic covariance identity behind the spatial Markov
decomposition. -/
theorem residualKernel_eq_killedGreen (hd : 0 < d) (V : Set (Fin d → R))
    (B : Finset (Fin d → R)) (hB : (B : Set (Fin d → R)) = exteriorBoundary V)
    (G : (Fin d → R) → (Fin d → R) → ℝ) (hG : ∀ x y, G x y = G y x)
    {x y : Fin d → R} (hx : x ∈ V) (hy : y ∈ V) (q : ℝ)
    (hgreen : ∀ z, G x z = killedGreen V x z + atExit V x (fun u => G u z) - q)
    (hm : q * (atExit V y (fun _ => 1)-1) = 0) :
    residualKernel B G (exitWeight V) x y = killedGreen V x y := by
  have he (z : Fin d → R) :
      G x z - (∑ u ∈ B, exitWeight V x u * G u z) = killedGreen V x z-q := by
    rw [← atExit_eq_finsetSum_exitWeight hd V x hx B (by rw [hB]) (fun u => G u z)]
    linarith only [hgreen z]
  unfold residualKernel
  apply residual_covariance_of_exit_identity B G hG _ x y _ q (he y)
  · intro z hz
    have hz' : z ∈ exteriorBoundary V := by rw [← hB]; exact hz
    simpa only [killedGreen_eq_zero_of_target_notMem V x z hz'.1, zero_sub] using he z
  · rw [atExit_eq_finsetSum_exitWeight hd V y hy B (by rw [hB])] at hm
    simpa only [mul_one] using hm

/-- Abächerli's torus residual covariance formula, before applying the
Gaussian linear map. -/
theorem torus_residualKernel_eq_killedGreen {n : ℕ+} (hd : 3 ≤ d)
    (V : Set (Torus d n)) (hV : V ⊂ univ) (B : Finset (Torus d n))
    (hB : (B : Set (Torus d n)) = exteriorBoundary V)
    {x y : Torus d n} (hx : x ∈ V) (hy : y ∈ V) :
    residualKernel B torusGreen (exitWeight V) x y = killedGreen V x y := by
  apply residualKernel_eq_killedGreen (by omega) V B hB torusGreen torusGreen_symm hx hy
    (occupation V x (fun _ => 1) / ((n : ℕ) : ℝ)^d)
  · exact lemma_2_6 d hd n V hV x
  · simp [torus_atExit_one (by omega) V hV y]

/-- The lattice residual covariance identity used in the coupling. -/
theorem lattice_residualKernel_eq_killedGreen (hd : 3 ≤ d)
    (V : Set (Lattice d)) (hV : V ⊂ univ) (B : Finset (Lattice d))
    (hB : (B : Set (Lattice d)) = exteriorBoundary V)
    {x y : Lattice d} (hx : x ∈ V) (hy : y ∈ V) :
    residualKernel B latticeGreen (exitWeight V) x y = killedGreen V x y := by
  have hsym (x y : Lattice d) : latticeGreen x y = latticeGreen y x :=
    tsum_congr fun k => transition_symm k x y
  apply residualKernel_eq_killedGreen (by omega) V B hB latticeGreen hsym hx hy 0
  · intro z
    simpa only [sub_zero] using lemma_2_5 d hd V hV x z
  · exact zero_mul _


open MeasureTheory ProbabilityTheory in
/-- Subtracting a finite linear combination of boundary values preserves
joint Gaussianity, also for the infinite-volume field. -/
theorem residualField_isGaussianProcess {S : Type} [DecidableEq S]
    {G : S → S → ℝ} {P : ProbabilityMeasure (S → ℝ)} (hP : IsGFF G P)
    (B : Finset S) (w : S → S → ℝ) :
    IsGaussianProcess (fun x (ω : S → ℝ) => ω x - ∑ z ∈ B, w x z * ω z)
      (P : Measure (S → ℝ)) := by
  apply hP.gaussian.of_isGaussianProcess
  intro x
  let I := insert x B
  let j (z : B) : I := ⟨z.val, mem_insert_of_mem z.property⟩
  let i : I := ⟨x, mem_insert_self _ _⟩
  let L : (I → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj i - ∑ z : B, w x z.val • ContinuousLinearMap.proj (j z)
  refine ⟨I, L, fun ω => ?_⟩
  simp [L, i, j, Finset.restrict_def, B.sum_attach (fun z => w x z * ω z)]

open MeasureTheory ProbabilityTheory in
/-- The first-exit residual is centered and its second moment is the
finite covariance expansion used in the spatial Markov decomposition. -/
theorem residualField_moments {S : Type} {G : S → S → ℝ}
    {P : ProbabilityMeasure (S → ℝ)} (hP : IsGFF G P)
    (B : Finset S) (w : S → S → ℝ) :
    let F := fun x (ω : S → ℝ) => ω x - ∑ z ∈ B, w x z * ω z
    (∀ x, (∫ ω, F x ω ∂P.toMeasure) = 0) ∧
      ∀ x y, (∫ ω, F x ω * F y ω ∂P.toMeasure) = residualKernel B G w x y := by
  let X (x : S) (ω : S → ℝ) := ω x
  let H (x z : S) (ω : S → ℝ) := w x z * X z ω
  let A (x : S) (ω : S → ℝ) := ∑ z ∈ B, H x z ω
  let F (x : S) (ω : S → ℝ) := X x ω - A x ω
  have hX (x : S) : MemLp (X x) 2 P.toMeasure :=
    (hP.gaussian.hasGaussianLaw_eval x).memLp_two
  have hH (x z : S) : MemLp (H x z) 2 P.toMeasure := (hX z).const_mul _
  have hA (x : S) : MemLp (A x) 2 P.toMeasure :=
    by
      have he : A x = ∑ z ∈ B, H x z := by
        funext ω
        simp [A, Finset.sum_apply]
      rw [he]
      exact memLp_finsetSum' B fun z _ => hH x z
  have hF (x : S) : MemLp (F x) 2 P.toMeasure := (hX x).sub (hA x)
  have hmean (x : S) : (∫ ω, F x ω ∂P.toMeasure) = 0 := by
    change (∫ ω, X x ω - A x ω ∂P.toMeasure) = 0
    rw [integral_sub ((hX x).integrable (by norm_num)) ((hA x).integrable (by norm_num))]
    change (∫ ω, X x ω ∂P.toMeasure) - (∫ ω, ∑ z ∈ B, H x z ω ∂P.toMeasure) = 0
    rw [integral_finsetSum B (fun z _ => (hH x z).integrable (by norm_num))]
    simp [X, H, integral_const_mul, hP.centered]
  have hcov (x y : S) : cov[X x, X y; P.toMeasure] = G x y := by
    rw [covariance_eq_sub (hX x) (hX y)]
    simp [X, hP.centered, hP.covariance]
  refine ⟨hmean, fun x y => ?_⟩
  change (∫ ω, F x ω * F y ω ∂P.toMeasure) = _
  have he := covariance_eq_sub (hF x) (hF y)
  rw [hmean x, hmean y, mul_zero, sub_zero] at he
  change cov[F x, F y; P.toMeasure] = (∫ ω, F x ω * F y ω ∂P.toMeasure) at he
  rw [← he]
  change cov[fun ω => X x ω - A x ω, fun ω => X y ω - A y ω; P.toMeasure] = _
  rw [covariance_fun_sub_fun_sub (hX x) (hA x) (hX y) (hA y)]
  change cov[X x, X y; P.toMeasure] - cov[X x, fun ω => ∑ z ∈ B, H y z ω; P.toMeasure] -
    cov[fun ω => ∑ z ∈ B, H x z ω, X y; P.toMeasure] +
    cov[fun ω => ∑ z ∈ B, H x z ω, fun ω => ∑ z ∈ B, H y z ω; P.toMeasure] = _
  rw [covariance_fun_sum_right' (fun z _ => hH y z) (hX x),
    covariance_fun_sum_left' (fun z _ => hH x z) (hX y)]
  rw [covariance_comm (fun ω => ∑ z ∈ B, H x z ω) (fun ω => ∑ z ∈ B, H y z ω),
    covariance_fun_sum_fun_sum' (fun z _ => hH y z) (fun z _ => hH x z)]
  simp only [H, covariance_const_mul_left, covariance_const_mul_right, hcov, residualKernel,
    Finset.mul_sum]
  rw [sub_right_comm (G x y)]
  congr 1
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => by ring

open MeasureTheory ProbabilityTheory in
/-- The residual law on the chosen sites has the restricted residual kernel. -/
theorem residualField_reindex_isGFF {S T : Type} [DecidableEq S] {G : S → S → ℝ}
    {P : ProbabilityMeasure (S → ℝ)} (hP : IsGFF G P)
    (B : Finset S) (w : S → S → ℝ) (e : T → S) :
    IsGFF (fun x y : T => residualKernel B G w (e x) (e y))
      (P.map fun ω (x : T) => ω (e x) - ∑ z ∈ B, w (e x) z * ω z) := by
  let F (x : S) (ω : S → ℝ) := ω x - ∑ z ∈ B, w x z * ω z
  let f (ω : S → ℝ) (x : T) := F (e x) ω
  have hF (x : S) : Measurable (F x) :=
    (measurable_pi_apply x).sub
      (Finset.measurable_sum B fun z _ => measurable_const.mul (measurable_pi_apply z))
  have hf : Measurable f := Measurable.of_eval fun x => hF (e x)
  have hg := residualField_isGaussianProcess hP B w
  obtain ⟨hm, hc⟩ := residualField_moments hP B w
  change IsGFF _ (P.map f)
  constructor
  · constructor
    intro I
    let J := I.image e
    let j (i : I) : J := ⟨e i.val, Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩⟩
    let L : (J → ℝ) →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (j i)
    have h := (hg.hasGaussianLaw J).map_fun L
    have hr : Measurable (fun ω : T → ℝ => I.restrict ω) :=
      Measurable.of_eval fun i => measurable_pi_apply i.val
    refine ⟨hr.aemeasurable, ?_⟩
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hr hf]
    exact h.isGaussian_map
  · intro x
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map hf.aemeasurable (measurable_pi_apply x).aestronglyMeasurable]
    exact hm (e x)
  · intro x y
    have hxy : Measurable (fun ω : T → ℝ => ω x * ω y) :=
      (measurable_pi_apply x).mul (measurable_pi_apply y)
    rw [ProbabilityMeasure.toMeasure_map, integral_map hf.aemeasurable hxy.aestronglyMeasurable]
    exact hc (e x) (e y)


open MeasureTheory in
theorem residualField_isGFF {S : Type} [DecidableEq S] {G : S → S → ℝ}
    {P : ProbabilityMeasure (S → ℝ)} (hP : IsGFF G P)
    (B : Finset S) (w : S → S → ℝ) (V : Set S) :
    IsGFF (fun x y : V => residualKernel B G w x y)
      (P.map fun ω (x : V) => ω x - ∑ z ∈ B, w x z * ω z) :=
  residualField_reindex_isGFF hP B w Subtype.val

open MeasureTheory in
/-- Identifying the killed walks on the two inner boxes identifies the
laws of their centered Gaussian residuals. -/
theorem innerBox_residual_laws_eq {n : ℕ+} (hd : 3 ≤ d)
    {P : ProbabilityMeasure (Torus d n → ℝ)} {L : ProbabilityMeasure (Lattice d → ℝ)}
    (hP : IsGFF torusGreen P) (hL : IsGFF latticeGreen L)
    (hT : torusInnerBox d n ⊂ univ) (hZ : latticeInnerBox d n ⊂ univ)
    (BT : Finset (Torus d n)) (BZ : Finset (Lattice d))
    (hBT : (BT : Set (Torus d n)) = exteriorBoundary (torusInnerBox d n))
    (hBZ : (BZ : Set (Lattice d)) = exteriorBoundary (latticeInnerBox d n)) :
    (P.map fun ω (x : torusInnerBox d n) =>
      ω x - ∑ z ∈ BT, exitWeight (torusInnerBox d n) x z * ω z) =
    (L.map fun ω (x : torusInnerBox d n) =>
      ω (liftSite x.val) - ∑ z ∈ BZ, exitWeight (latticeInnerBox d n) (liftSite x.val) z * ω z) := by
  classical
  let e (x : torusInnerBox d n) := liftSite x.val
  have htorus := residualField_isGFF hP BT (exitWeight (torusInnerBox d n)) (torusInnerBox d n)
  have hlattice := residualField_reindex_isGFF hL BZ (exitWeight (latticeInnerBox d n)) e
  have he : (fun x y : torusInnerBox d n =>
      residualKernel BT torusGreen (exitWeight (torusInnerBox d n)) x y) =
      (fun x y : torusInnerBox d n =>
        residualKernel BZ latticeGreen (exitWeight (latticeInnerBox d n)) (e x) (e y)) := by
    funext x y
    rw [torus_residualKernel_eq_killedGreen hd _ hT BT hBT x.property y.property,
      lattice_residualKernel_eq_killedGreen hd _ hZ BZ hBZ
        (show e x ∈ latticeInnerBox d n from x.property)
        (show e y ∈ latticeInnerBox d n from y.property)]
    exact killedGreen_inner_lift x.val y.val
  rw [he] at htorus
  exact finite_isGFF_unique htorus hlattice

omit [DecidableEq R] in
/-- A finite box has finitely many exterior neighbors. -/
theorem exteriorBoundary_finite {V : Set (Fin d → R)} (hV : V.Finite) :
    (exteriorBoundary V).Finite := by
  let addNeighbor (p : (Fin d → R) × Fin d) := p.1 + Pi.single p.2 1
  let subNeighbor (p : (Fin d → R) × Fin d) := p.1 - Pi.single p.2 1
  have h := hV.prod (finite_univ (α := Fin d))
  apply ((h.image addNeighbor).union (h.image subNeighbor)).subset
  rintro z ⟨_, x, hx, i, rfl | rfl⟩
  · exact Or.inl ⟨(x, i), ⟨hx, mem_univ _⟩, rfl⟩
  · exact Or.inr ⟨(x, i), ⟨hx, mem_univ _⟩, rfl⟩

open MeasureTheory in
/-- The finite first-exit sums on the two inner boxes give the same
residual law under the two original field measures. -/
theorem exists_innerBox_residual_laws_eq {n : ℕ+} (hd : 3 ≤ d)
    {P : ProbabilityMeasure (Torus d n → ℝ)} {L : ProbabilityMeasure (Lattice d → ℝ)}
    (hP : IsGFF torusGreen P) (hL : IsGFF latticeGreen L) :
    ∃ (BT : Finset (Torus d n)) (BZ : Finset (Lattice d)),
      (BT : Set (Torus d n)) = exteriorBoundary (torusInnerBox d n) ∧
      (BZ : Set (Lattice d)) = exteriorBoundary (latticeInnerBox d n) ∧
      (P.map fun ω (x : torusInnerBox d n) =>
        ω x - ∑ z ∈ BT, exitWeight (torusInnerBox d n) x z * ω z) =
      (L.map fun ω (x : torusInnerBox d n) =>
        ω (liftSite x.val) - ∑ z ∈ BZ,
          exitWeight (latticeInnerBox d n) (liftSite x.val) z * ω z) := by
  classical
  have hz : (0 : Lattice d) ∉ latticeInnerBox d n := by
    intro h
    have hi := h ⟨0, by omega⟩
    simpa using hi.1
  have ht : (0 : Torus d n) ∉ torusInnerBox d n := by
    intro h
    have he : liftSite (0 : Torus d n) = 0 := by
      funext i
      simp [liftSite]
    exact hz (he ▸ h)
  have proper {S : Type} {U : Set S} {z : S} (hz : z ∉ U) : U ⊂ univ :=
    ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun h => hz (h ▸ mem_univ z)⟩
  have hfZ : (latticeInnerBox d n).Finite :=
    Set.Finite.pi' fun _ => finite_Icc _ _
  let BT := (Set.toFinite (exteriorBoundary (torusInnerBox d n))).toFinset
  let BZ := (exteriorBoundary_finite hfZ).toFinset
  have hBT : (BT : Set (Torus d n)) = exteriorBoundary (torusInnerBox d n) :=
    Set.Finite.coe_toFinset _
  have hBZ : (BZ : Set (Lattice d)) = exteriorBoundary (latticeInnerBox d n) :=
    Set.Finite.coe_toFinset _
  exact ⟨BT, BZ, hBT, hBZ, innerBox_residual_laws_eq hd hP hL
    (proper ht) (proper hz) BT BZ hBT hBZ⟩

open MeasureTheory ProbabilityTheory Filter in
open scoped ProbabilityTheory in
/-- Equal pushforward laws can be realized by equal residuals on a coupling.
Disintegrate each original field law over the common residual law. -/
theorem exists_coupling_of_map_eq {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [StandardBorelSpace A] [StandardBorelSpace B]
    [Nonempty A] [Nonempty B] [MeasurableEq C]
    {P : ProbabilityMeasure A} {Q : ProbabilityMeasure B}
    {f : A → C} {g : B → C} (hf : Measurable f) (hg : Measurable g)
    (hfg : P.map f = Q.map g) :
    ∃ J : ProbabilityMeasure (A × B), J.map Prod.fst = P ∧ J.map Prod.snd = Q ∧
      ∀ᵐ p ∂J.toMeasure, f p.1 = g p.2 := by
  let M := (P.map f).toMeasure
  let K := condDistrib id f P.toMeasure
  let L := condDistrib id g Q.toMeasure
  let N := M ⊗ₘ (K ×ₖ L)
  let u (p : C × (A × B)) := (p.1, p.2.1)
  let v (p : C × (A × B)) := (p.1, p.2.2)
  have hu : Measurable u := measurable_fst.prodMk measurable_snd.fst
  have hv : Measurable v := measurable_fst.prodMk measurable_snd.snd
  have h₁ : N.map u = M ⊗ₘ K := by
    ext s hs
    rw [Measure.map_apply hu hs, Measure.compProd_apply (hu hs), Measure.compProd_apply hs]
    apply lintegral_congr
    intro c
    change (K ×ₖ L) c (Prod.fst ⁻¹' (Prod.mk c ⁻¹' s)) = K c (Prod.mk c ⁻¹' s)
    rw [← Measure.map_apply measurable_fst (measurable_prodMk_left hs)]
    rw [← Kernel.fst_apply, Kernel.fst_prod]
  have h₂ : N.map v = M ⊗ₘ L := by
    ext s hs
    rw [Measure.map_apply hv hs, Measure.compProd_apply (hv hs), Measure.compProd_apply hs]
    apply lintegral_congr
    intro c
    change (K ×ₖ L) c (Prod.snd ⁻¹' (Prod.mk c ⁻¹' s)) = L c (Prod.mk c ⁻¹' s)
    rw [← Measure.map_apply measurable_snd (measurable_prodMk_left hs)]
    rw [← Kernel.snd_apply, Kernel.snd_prod]
  have hP : M ⊗ₘ K = P.toMeasure.map (fun x => (f x, x)) :=
    compProd_map_condDistrib hf.aemeasurable aemeasurable_id
  have hQ : M ⊗ₘ L = Q.toMeasure.map (fun x => (g x, x)) := by
    change (P.map f).toMeasure ⊗ₘ L = _
    rw [hfg]
    exact compProd_map_condDistrib hg.aemeasurable aemeasurable_id
  have hf' : Measurable (fun x => (f x, x)) := hf.prodMk measurable_id
  have hg' : Measurable (fun x => (g x, x)) := hg.prodMk measurable_id
  let J := N.toProbabilityMeasure.map Prod.snd
  have hp : (J.map Prod.fst).toMeasure = P.toMeasure := by
    change (N.map Prod.snd).map Prod.fst = _
    rw [Measure.map_map measurable_fst measurable_snd]
    change N.map (Prod.snd ∘ u) = _
    rw [← Measure.map_map measurable_snd hu, h₁, hP,
      Measure.map_map measurable_snd hf', Function.comp_def]
    simp
  have hq : (J.map Prod.snd).toMeasure = Q.toMeasure := by
    change (N.map Prod.snd).map Prod.snd = _
    rw [Measure.map_map measurable_snd measurable_snd]
    change N.map (Prod.snd ∘ v) = _
    rw [← Measure.map_map measurable_snd hv, h₂, hQ,
      Measure.map_map measurable_snd hg', Function.comp_def]
    simp
  refine ⟨J, Subtype.ext hp, Subtype.ext hq, ?_⟩
  have hfu : ∀ᵐ p ∂N, f p.2.1 = p.1 := by
    have hh : ∀ᵐ p ∂N.map u, f p.2 = p.1 := by
      rw [h₁, hP]
      exact (ae_map_iff hf'.aemeasurable
        (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst)).2
          (Eventually.of_forall fun _ => rfl)
    exact ae_of_ae_map hu.aemeasurable hh
  have hgv : ∀ᵐ p ∂N, g p.2.2 = p.1 := by
    have hh : ∀ᵐ p ∂N.map v, g p.2 = p.1 := by
      rw [h₂, hQ]
      exact (ae_map_iff hg'.aemeasurable
        (measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst)).2
          (Eventually.of_forall fun _ => rfl)
    exact ae_of_ae_map hv.aemeasurable hh
  change ∀ᵐ p ∂N.map Prod.snd, f p.1 = g p.2
  refine (ae_map_iff measurable_snd.aemeasurable
    (measurableSet_eq_fun (hf.comp measurable_fst) (hg.comp measurable_snd))).2 ?_
  filter_upwards [hfu, hgv] with p hp hq using hp.trans hq.symm

open MeasureTheory ProbabilityTheory in
/-- A coupling of the original field laws whose first-exit residuals agree
throughout the inner box. -/
theorem exists_innerBox_residual_coupling {n : ℕ+} (hd : 3 ≤ d)
    {P : ProbabilityMeasure (Torus d n → ℝ)} {L : ProbabilityMeasure (Lattice d → ℝ)}
    (hP : IsGFF torusGreen P) (hL : IsGFF latticeGreen L) :
    ∃ (BT : Finset (Torus d n)) (BZ : Finset (Lattice d)) (J : ProbabilityMeasure (PairFields d n)),
      (BT : Set (Torus d n)) = exteriorBoundary (torusInnerBox d n) ∧
      (BZ : Set (Lattice d)) = exteriorBoundary (latticeInnerBox d n) ∧
      J.map Prod.fst = P ∧ J.map Prod.snd = L ∧
      ∀ᵐ ω ∂J.toMeasure, ∀ x ∈ torusInnerBox d n,
        ω.1 x - ω.2 (liftSite x) =
          (∑ z ∈ BT, exitWeight (torusInnerBox d n) x z * ω.1 z) -
          (∑ z ∈ BZ, exitWeight (latticeInnerBox d n) (liftSite x) z * ω.2 z) := by
  obtain ⟨BT, BZ, hBT, hBZ, he⟩ := exists_innerBox_residual_laws_eq hd hP hL
  let f (ω : Torus d n → ℝ) (x : torusInnerBox d n) :=
    ω x - ∑ z ∈ BT, exitWeight (torusInnerBox d n) x z * ω z
  let g (ω : Lattice d → ℝ) (x : torusInnerBox d n) :=
    ω (liftSite x.val) - ∑ z ∈ BZ, exitWeight (latticeInnerBox d n) (liftSite x.val) z * ω z
  have hf : Measurable f := Measurable.of_eval fun x =>
    (measurable_pi_apply x.val).sub
      (Finset.measurable_sum BT fun z _ => measurable_const.mul (measurable_pi_apply z))
  have hg : Measurable g := Measurable.of_eval fun x =>
    (measurable_pi_apply (liftSite x.val)).sub
      (Finset.measurable_sum BZ fun z _ => measurable_const.mul (measurable_pi_apply z))
  obtain ⟨J, hJT, hJZ, hJ⟩ := exists_coupling_of_map_eq hf hg he
  refine ⟨BT, BZ, J, hBT, hBZ, hJT, hJZ, ?_⟩
  filter_upwards [hJ] with ω hω x hx
  have h := congrFun hω ⟨x, hx⟩
  change ω.1 x - _ = ω.2 (liftSite x) - _ at h
  linarith only [h]

open MeasureTheory ProbabilityTheory in
/-- The first-exit average is centered Gaussian. Its variance is the double
boundary sum in Abächerli's estimates (2.8) and (2.10). -/
theorem boundaryAverage_gaussian_variance {S : Type} {G : S → S → ℝ}
    {P : ProbabilityMeasure (S → ℝ)} (hP : IsGFF G P)
    (B : Finset S) (w : S → ℝ) :
    let H (ω : S → ℝ) := ∑ z ∈ B, w z * ω z
    HasGaussianLaw H P.toMeasure ∧ (∫ ω, H ω ∂P.toMeasure) = 0 ∧
      Var[H; P.toMeasure] = ∑ z ∈ B, ∑ y ∈ B, w z * w y * G z y := by
  let X (z : S) (ω : S → ℝ) := ω z
  let Y (z : S) (ω : S → ℝ) := w z * X z ω
  have hGauss : HasGaussianLaw (fun ω => ∑ z ∈ B, Y z ω) P.toMeasure := by
    let A : (B → ℝ) →L[ℝ] ℝ := ∑ z : B, w z.val • ContinuousLinearMap.proj z
    have h := (hP.gaussian.hasGaussianLaw B).map_fun A
    convert h using 1
    funext ω
    simp [A, Y, X, Finset.restrict_def, B.sum_attach (fun z => w z * ω z)]
  have hLp (z : S) : MemLp (Y z) 2 P.toMeasure :=
    (hP.gaussian.hasGaussianLaw_eval z).memLp_two.const_mul _
  have hcov (z y : S) : cov[X z, X y; P.toMeasure] = G z y := by
    rw [covariance_eq_sub (hP.gaussian.hasGaussianLaw_eval z).memLp_two
      (hP.gaussian.hasGaussianLaw_eval y).memLp_two]
    simp [hP.centered, hP.covariance]
  refine ⟨hGauss, ?_, ?_⟩
  · change (∫ ω, ∑ z ∈ B, Y z ω ∂P.toMeasure) = 0
    rw [integral_finsetSum B fun z _ => (hLp z).integrable (by norm_num)]
    simp [Y, X, integral_const_mul, hP.centered]
  · rw [← covariance_self hGauss.aemeasurable]
    rw [covariance_fun_sum_fun_sum' (fun z _ => hLp z) (fun z _ => hLp z)]
    simp only [Y, covariance_const_mul_left, covariance_const_mul_right, hcov, mul_assoc]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring

end ZeroAverageGFF
