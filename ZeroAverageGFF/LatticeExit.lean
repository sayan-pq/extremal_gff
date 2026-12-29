module
public import ZeroAverageGFF.Transience
public import ZeroAverageGFF.GreenEstimates

@[expose] public section
noncomputable section
open Filter Finset
open scoped Topology
namespace ZeroAverageGFF
variable {d : ℕ}

/-! # Splitting the lattice Green function at the first exit -/

section Operators

variable {R : Type} [AddGroup R] [One R]
variable (V : Set (Fin d → R)) (f g : (Fin d → R) → ℝ)

theorem step_add : step (f + g) = step f + step g := by
  ext x
  simp only [step, Pi.add_apply, ← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun _ _ => ?_
  ring

theorem step_hasSum {u : ℕ → (Fin d → R) → ℝ} {v : (Fin d → R) → ℝ}
    (hu : ∀ x, HasSum (fun k => u k x) (v x)) (x : Fin d → R) :
    HasSum (fun k => step (u k) x) (step v x) := by
  unfold step
  apply HasSum.div_const
  exact hasSum_sum fun i _ =>
    (hu (x + Pi.single i 1)).add (hu (x - Pi.single i 1))

theorem killedStep_add : killedStep V (f + g) = killedStep V f + killedStep V g := by
  ext x
  by_cases hx : x ∈ V <;> simp [killedStep, step_add, hx]

theorem killed_iterate_add (n : ℕ) :
    (killedStep V)^[n] (f + g) = (killedStep V)^[n] f + (killedStep V)^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, killedStep_add]

theorem killed_iterate_nonneg (hf : 0 ≤ f) (n : ℕ) :
    0 ≤ (killedStep V)^[n] f := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Set.indicator_nonneg (fun x _ => step_nonneg ih x)

theorem killed_iterate_le (hf : 0 ≤ f) (n : ℕ) :
    (killedStep V)^[n] f ≤ step^[n] f := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact le_trans (Set.indicator_le_self' (fun x _ =>
      step_nonneg (killed_iterate_nonneg V f hf n) x)) (step_mono ih)

end Operators

theorem latticeGreen_nonneg (x y : Lattice d) : 0 ≤ latticeGreen x y :=
  tsum_nonneg fun k => transition_nonneg k x y

theorem latticeGreen_tail (hd : 3 ≤ d) (y : Lattice d) (n : ℕ) (x : Lattice d) :
    HasSum (fun k => transition (k+n) x y)
      (step^[n] (fun z => latticeGreen z y) x) := by
  induction n generalizing x with
  | zero => exact (summable_transition hd x y).hasSum
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp_rw [← Nat.add_assoc, transition_succ]
    exact step_hasSum (u := fun k z => transition (k+n) z y) ih x

theorem latticeGreen_equation (hd : 3 ≤ d) (x y : Lattice d) :
    latticeGreen x y = (if x = y then 1 else 0) + step (fun z => latticeGreen z y) x := by
  calc
    _ = transition 0 x y + ∑' k, transition (k + 1) x y :=
      (summable_transition hd x y).tsum_eq_zero_add
    _ = _ := by rw [(latticeGreen_tail hd y 1 x).tsum_eq]; rfl

theorem killed_green_tendsto (hd : 3 ≤ d) (V : Set (Lattice d)) (x y : Lattice d) :
    Tendsto (fun n => (killedStep V)^[n] (fun z => latticeGreen z y) x) atTop (𝓝 0) := by
  have h : 0 ≤ (fun z => latticeGreen z y) := fun z => latticeGreen_nonneg z y
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_sum_nat_add (fun n => transition n x y))
  · exact fun n => killed_iterate_nonneg V _ h n x
  · intro n
    dsimp only
    rw [(latticeGreen_tail hd y n x).tsum_eq]
    exact killed_iterate_le V _ h n x

/-- Lemma 2.5, including arbitrary infinite sets. The remainder is bounded by the
tail of the unrestricted series, even if the walk can stay in V forever. -/
theorem lemma_2_5 : Lemma25 := by
  intro d hd V _ x y
  let G := fun z => latticeGreen z y
  let f := V.indicator (fun z => if z = y then (1 : ℝ) else 0)
  let g := Vᶜ.indicator G
  let A := fun n : ℕ => (killedStep V)^[n] f x
  let B := fun n : ℕ => (killedStep V)^[n] g x
  let H := fun n : ℕ => (killedStep V)^[n] G x
  have hA : ∀ n, 0 ≤ A n := by
    intro n
    apply killed_iterate_nonneg
    apply Set.indicator_nonneg
    intro z _
    split <;> simp
  have hB : ∀ n, 0 ≤ B n := fun n => killed_iterate_nonneg V g
    (Set.indicator_nonneg fun z _ => latticeGreen_nonneg z y) n x
  have hsplit : G = f + g + killedStep V G := by
    ext z
    by_cases hz : z ∈ V
    · simpa [G, f, g, killedStep, hz] using latticeGreen_equation hd z y
    · simp [f, g, killedStep, hz]
  have hdiff (n : ℕ) : A n + B n = H n - H (n+1) := by
    rw [eq_sub_iff_add_eq]
    change _ + (killedStep V)^[n+1] G x = (killedStep V)^[n] G x
    conv_rhs => rw [hsplit, killed_iterate_add, killed_iterate_add]
    rw [Function.iterate_succ_apply]
    rfl
  have ht : HasSum (fun n => A n + B n) (G x) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => add_nonneg (hA n) (hB n))]
    simp_rw [hdiff, sum_range_sub']
    have hr : Tendsto H atTop (𝓝 0) := killed_green_tendsto hd V x y
    change Tendsto (fun n => H 0 - H n) atTop (𝓝 (H 0))
    simpa only [sub_zero] using (tendsto_const_nhds (x := H 0)).sub hr
  have ha : Summable A := .of_nonneg_of_le hA (fun n => le_add_of_nonneg_right (hB n)) ht.summable
  have hb : Summable B := .of_nonneg_of_le hB (fun n => le_add_of_nonneg_left (hA n)) ht.summable
  exact ht.tsum_eq.symm.trans (ha.tsum_add hb)

end ZeroAverageGFF
