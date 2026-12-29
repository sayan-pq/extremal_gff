module
public import ZeroAverageGFF.VagueSeries
public import Mathlib.Topology.MetricSpace.PiNat

/-! # The metric of Lemma 3.1 from a determining test family -/

@[expose] public section
noncomputable section
open Topology
open scoped PiCountable

namespace ZeroAverageGFF

private def weight (i : ℕ) : ℝ := (1 / 2) ^ (i + 1)

private theorem weight_pos (i : ℕ) : 0 < weight i := by unfold weight; positivity

private def weightedCoordinates (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => weight i * x i

private theorem weightedCoordinates_continuous : Continuous weightedCoordinates := by
  apply continuous_pi
  intro i
  cases i with
  | zero => exact continuous_const
  | succ i => exact continuous_const.mul (continuous_apply i)

private theorem weightedCoordinates_leftInverse :
    Function.LeftInverse (fun (y : ℕ → ℝ) i => y (i+1) / weight i) weightedCoordinates := by
  intro x
  funext i
  change weight i * x i / weight i = x i
  rw [mul_comm, mul_div_cancel_right₀ _ (weight_pos i).ne']

private theorem weightedCoordinates_inducing : IsInducing weightedCoordinates := by
  apply IsInducing.of_comp weightedCoordinates_continuous
    (continuous_pi fun i => (continuous_apply (i+1)).div_const (weight i))
  rw [weightedCoordinates_leftInverse.comp_eq_id]
  exact IsInducing.id

private theorem weightedCoordinates_dist (x y : ℕ → ℝ) :
    dist (weightedCoordinates x) (weightedCoordinates y) =
      ∑' i, weight i * min |x i - y i| 1 := by
  rw [PiCountable.dist_eq_tsum, (PiCountable.dist_summable _ _).tsum_eq_zero_add]
  simp only [weightedCoordinates, dist_self, min_eq_right (show (0 : ℝ) ≤ 2⁻¹ ^ Encodable.encode 0 by positivity),
    zero_add]
  apply tsum_congr
  intro i
  rw [Encodable.encode_nat, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (weight_pos i),
    mul_min_of_nonneg _ _ (weight_pos i).le, mul_one, min_comm]
  simp only [weight, one_div]

/-- Using Mathlib's series metric on a countable product, recover exactly the
distance in the paper by scaling each coordinate and inserting a zero coordinate. -/
theorem metrizesVague_of_coordinates {d : ℕ} (h : ℕ → Test d)
    (ht : ∀ i, IsTest (h i))
    (hinj : Function.Injective (fun (ν : BoxProcess d) i => ν.eval (h i)))
    (hind : IsInducing (fun (ν : BoxProcess d) i => ν.eval (h i))) : MetrizesVague h := by
  let e : BoxProcess d → (ℕ → ℝ) := weightedCoordinates ∘ fun ν i => ν.eval (h i)
  let m := MetricSpace.induced e (weightedCoordinates_leftInverse.injective.comp hinj)
    PiCountable.metricSpace
  refine ⟨ht, m, ?_, ?_⟩
  · exact (weightedCoordinates_inducing.comp hind).eq_induced.symm
  · intro μ ν
    exact weightedCoordinates_dist _ _

end ZeroAverageGFF
