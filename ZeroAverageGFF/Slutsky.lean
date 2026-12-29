module
public import ZeroAverageGFF.Reductions
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Slutsky transfer for a sequence of different coupling spaces -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Metric
open scoped Topology ENNReal

namespace ZeroAverageGFF

theorem transfer_weak_limit {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)]
    (Q : ∀ n, ProbabilityMeasure (Ω n)) (f g : ∀ n, Ω n → X)
    (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n))
    (hclose : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => prob (Q n) {ω | ε ≤ dist (f n ω) (g n ω)}) atTop (𝓝 0))
    {η : ProbabilityMeasure X}
    (ht : Tendsto (fun n => (Q n).map (g n)) atTop (𝓝 η)) :
    Tendsto (fun n => (Q n).map (f n)) atTop (𝓝 η) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  have hthick := tendsto_measure_cthickening_of_isClosed (μ := η.toMeasure)
    ⟨1, one_pos, measure_ne_top _ _⟩ hF
  apply ge_of_tendsto (hthick.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  let bad := fun n => {ω | ε ≤ dist (f n ω) (g n ω)}
  have he : Tendsto (fun n => (Q n).toMeasure (bad n)) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (hclose ε hε)
    simpa only [prob, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_zero, bad] using h
  have H := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht
    (isClosed_cthickening (δ := ε) (E := F))
  refine le_trans ?_ ((ENNReal.limsup_add_of_right_tendsto_zero he _).le.trans H)
  refine limsup_le_limsup ?_ ⟨⊥, fun _ _ => bot_le⟩
    ⟨⊤, Eventually.of_forall fun _ => le_top⟩
  filter_upwards with n
  simp only [Pi.add_apply, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (hf n) hF.measurableSet, Measure.map_apply (hg n) isClosed_cthickening.measurableSet]
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro ω hω
  by_cases h : ε ≤ dist (f n ω) (g n ω)
  · exact Or.inr h
  · exact Or.inl (mem_cthickening_of_dist_le (g n ω) (f n ω) ε F hω
      (by rw [dist_comm]; exact (lt_of_not_ge h).le))

theorem law_comp {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (P : ProbabilityMeasure Ω) {f : Ω → X} {g : X → Y} (hf : Measurable f) (hg : Measurable g) :
    P.map (g ∘ f) = (P.map f).map g := by
  exact Subtype.ext (Measure.map_map hg hf).symm

theorem slutskyStep : SlutskyStep := by
  intro d _ P L Q hQ hclose η hη
  obtain ⟨h, ⟨_, m, hm, hdist⟩, hclose⟩ := hclose
  let : MetricSpace (BoxProcess d) := m.replaceTopology hm.symm
  let f := fun n : ℕ+ => (etaTilde ∘ Prod.fst : PairFields d n → BoxProcess d)
  let g := fun n : ℕ+ => (zeta n ∘ Prod.snd : PairFields d n → BoxProcess d)
  have hf (n : ℕ+) : (Q n).map (f n) = (P n).map etaTilde := by
    unfold f
    rw [law_comp _ measurable_fst continuous_etaTilde.measurable, (hQ n).1]
  have hg (n : ℕ+) : (Q n).map (g n) = L.map (zeta n) := by
    unfold g
    rw [law_comp _ measurable_snd continuous_zeta.measurable, (hQ n).2]
  simp_rw [← hf]
  apply transfer_weak_limit Q f g (fun _ => continuous_etaTilde.measurable.comp measurable_fst)
    (fun _ => continuous_zeta.measurable.comp measurable_snd)
  · have hd : ∀ μ ν : BoxProcess d, dist μ ν = rho h μ ν := hdist
    simp_rw [hd]
    exact hclose
  · simp_rw [hg]
    exact hη.2

end ZeroAverageGFF
