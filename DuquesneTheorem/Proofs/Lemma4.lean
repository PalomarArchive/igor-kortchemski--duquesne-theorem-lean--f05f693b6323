/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import DuquesneTheorem.Defs
public import BGW.Probability.WeakConvergence
public import BGW.Probability.Rounding
public import BGW.StableTrees.ExactPairDensity
public import BGW.StableTrees.NonmonotoneNorming
public import BGW.StableTrees.Attraction.Norming

/-!
# Helpers for `lemma4`

Truncation of the exact-size prefix density on compact intervals of positive walk values.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open BGW BGW.Skorokhod BGW.StableTrees

namespace DuquesneTheorem.Lemma4

open DiscreteForest ExactPrefix ExactPair TailPair
open DiscreteBridge (endValue)

private theorem nondegenerate {μ : PMF ℕ} {θ : ℝ} (h : MainAssumptions μ θ) :
    μ 1 ≠ 1 := by
  intro he
  have hs := (μ.apply_eq_one_iff 1).mp he
  have hz (k : ℕ) (hk : k ≠ 1) : μ k = 0 := by
    rw [μ.apply_eq_zero_iff, hs]
    exact hk
  rcases h.domain with ⟨_, hp, _⟩ | ⟨L, hL, heq⟩
  · have hzero : offspringVariance μ = 0 := by
      unfold offspringVariance
      suffices (fun k : ℕ => ENNReal.ofReal (((k : ℝ) - 1) ^ 2) * μ k) = 0 by
        rw [this]; simp
      funext k
      by_cases hk : k = 1
      · subst k
        simp
      · simp [hz k hk]
    rw [hzero] at hp
    exact (lt_irrefl 0) hp
  · obtain ⟨N, hN⟩ := eventually_atTop.mp hL.2.2.1
    let j : ℕ := max 2 ⌈N⌉₊
    have hj : 2 ≤ j := le_max_left _ _
    have hNj : N ≤ (j : ℝ) :=
      (Nat.le_ceil N).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hm : μ.toMeasure (Ici j) = 0 := by
      apply (PMF.toMeasure_apply_eq_zero_iff μ (measurableSet_Ici : MeasurableSet (Ici j))).2
      rw [hs]
      exact disjoint_singleton_left.mpr (by simp; omega)
    have hh := heq j (by omega)
    rw [hm, ENNReal.toReal_zero] at hh
    have hjpos : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    exact (mul_pos (Real.rpow_pos_of_pos hjpos _) (hN j hNj)).ne' hh.symm

private theorem norming_bridge {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1) (hB : IsNorming μ θ B) :
    ∃ B' : ℕ → ℝ, StableDomain μ θ B' ∧
      Tendsto (fun n => B n / B' n) atTop (𝓝 1) := by
  open BGW.Probability.RandomWalk BGW.Probability.RealWalk in
  have hatt : Attraction.IsStableAttracted (stepLaw μ) θ 0 B := by
    refine ⟨hB.index_mem, eventually_atTop.mp hB.pos, (stableLaw θ : Measure ℝ),
      inferInstance, ?_, ?_⟩
    · intro lam hlam
      exact integral_exp_neg_mul_stableLaw hB.index_mem hlam.le
    · intro f
      have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hB.converges) f
      refine h.congr' ?_
      filter_upwards [] with n
      have hmap : (scaledSumLaw (realOffspringStepLaw μ) B n : Measure ℝ) =
          (intWalk (stepLaw μ) n).map (fun z : ℤ => (z : ℝ) / B n) := by
        change Measure.map (fun x : ℝ => x / B n)
          (sumLaw (castLaw (stepLaw μ)) n : Measure ℝ) = _
        rw [sumLaw_castLaw, Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
      rw [hmap]
      simp
  have hmean := Attraction.mean_stepLaw hc
  have hattm : Attraction.IsStableAttracted (stepLaw μ) θ
      (BGW.Probability.RandomWalk.mean (stepLaw μ)) B := by rwa [hmean]
  have hcanm := Attraction.Norming.locallimit_i (stepLaw μ)
    (Attraction.stepLaw_lt_neg_one μ) (Attraction.integrable_stepLaw hc) ⟨B, hattm⟩
  have hmono := (Attraction.Norming.locallimit_ii (stepLaw μ)
    (Attraction.stepLaw_lt_neg_one μ) (Attraction.integrable_stepLaw hc) ⟨B, hattm⟩).1
  have hcan : Attraction.IsStableAttracted (stepLaw μ) θ 0
      (Attraction.norming (stepLaw μ) θ) := by rwa [hmean] at hcanm
  obtain ⟨B', hEq, hdom⟩ := hcan.exists_stableDomain hc hne hmono
  refine ⟨B', hdom, ?_⟩
  have hratio := Attraction.TransformConvergence.norming_ratio_tendsto_one
    (stepLaw μ) hatt hcan
  apply hratio.congr'
  filter_upwards [hEq] with n hn
  rw [hn]

private theorem gamma_continuousOn {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) {a l u : ℝ}
    (ha : a < 1) (hl : 0 < l) : ContinuousOn (gammaA θ a) (Icc l u) :=
  (continuousOn_gammaA hθ).comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hx => ⟨ha, hl.trans_le hx.1⟩)

private theorem weight_uniform_on_interval {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B) {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1)
    {l u ε : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hε : 0 < ε) :
    ∀ᶠ n in atTop, Admissible μ n → ∀ x : D (a : ℝ) ℝ,
      endValue a x ∈ Icc l u → LatticeGood μ B n a x →
      |prefixWeightFn μ B n a x - gammaA θ a (endValue a x)| ≤ ε := by
  have hL : 0 < l / 2 := half_pos hl
  have hLU : l / 2 ≤ u + 1 := by linarith
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (gamma_continuousOn h.alpha_mem (show (a : ℝ) < 1 from ha.2) hL :
        ContinuousOn (gammaA θ a) (Icc (l / 2) (u + 1)))) (ε / 2) (half_pos hε)
  have hsmall : ∀ᶠ n in atTop, 2 / B n < min δ (min (l / 2) 1) :=
    ((Scalar.tendsto_atTop h).const_div_atTop (2 : ℝ)).eventually
      (Iio_mem_nhds (lt_min hδ (lt_min hL zero_lt_one)))
  filter_upwards [hsmall, eventually_gt_atTop 0,
    exactPrefixWeight_uniform h (show (a : ℝ) ∈ Ioo 0 1 from ⟨ha.1, ha.2⟩)
      hL hLU (half_pos hε)] with n hn hnpos hweight hadm x hx hxgood
  let j := prefixStack B n a x
  let y := endValue a x
  have hB := h.pos n hnpos
  have hj : 0 ≤ round (y * B n) + 1 := by
    have hp := hxgood.1
    change 1 ≤ (round (y * B n) + 1).toNat at hp
    omega
  have hcast : (j : ℝ) = (round (y * B n) : ℝ) + 1 := by
    change (((round (y * B n) + 1).toNat : ℕ) : ℝ) = _
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hj, Int.cast_add, Int.cast_one]
  have hd : |(j : ℝ) / B n - y| ≤ 2 / B n := by
    rw [div_sub' hB.ne', abs_div, abs_of_pos hB]
    apply div_le_div_of_nonneg_right _ hB.le
    rw [hcast, mul_comm (B n) y]
    have hr := abs_sub_round (y * B n)
    rw [abs_sub_comm] at hr
    calc
      |(round (y * B n) : ℝ) + 1 - y * B n| =
          |((round (y * B n) : ℝ) - y * B n) + 1| := by congr 1; ring
      _ ≤ |(round (y * B n) : ℝ) - y * B n| + |(1 : ℝ)| := abs_add_le _ _
      _ ≤ 2 := by rw [abs_one]; linarith
  have hy : y ∈ Icc l u := hx
  have hdy := abs_lt.mp (hd.trans_lt (hn.trans_le (min_le_right _ _)))
  have hjmem : (j : ℝ) / B n ∈ Icc (l / 2) (u + 1) :=
    ⟨by linarith [hy.1, hdy.1, min_le_left (l / 2) (1 : ℝ)],
     by linarith [hy.2, hdy.2, min_le_right (l / 2) (1 : ℝ)]⟩
  have hymem : y ∈ Icc (l / 2) (u + 1) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hgam := hclose _ hjmem _ hymem
    (by rw [Real.dist_eq]; exact hd.trans_lt (hn.trans_le (min_le_left _ _)))
  rw [Real.dist_eq] at hgam
  have hw := hweight hadm j hjmem.1 hjmem.2 hxgood.2
  change |prefixWeightFn μ B n a x - gammaA θ a ((j : ℝ) / B n)| ≤ ε / 2 at hw
  change |prefixWeightFn μ B n a x - gammaA θ a y| ≤ ε
  exact (abs_sub_le _ (gammaA θ a ((j : ℝ) / B n)) _).trans (by linarith)

private theorem cutoffs {E : Type*} [MeasurableSpace E] (Q : ProbabilityMeasure E)
    {e : E → ℝ} (he : Measurable e) :
    ∃ r : ℕ → ℝ, (∀ m : ℕ, (m : ℝ) + 1 < r m) ∧
      ∀ m, ∀ᵐ z ∂(Q : Measure E), e z ≠ 1 / r m ∧ e z ≠ r m := by
  let S := {t : ℝ | 0 < (Q : Measure E) {z | e z = t}}
  have hS : S.Countable := Measure.countable_meas_level_set_pos he
  have hbad : (S ∪ (fun t : ℝ => 1 / t) ⁻¹' S).Countable :=
    hS.union (hS.preimage (f := fun t : ℝ => 1 / t) (by
      simpa only [one_div] using (inv_injective : Function.Injective (Inv.inv : ℝ → ℝ))))
  have hchoose (m : ℕ) : ∃ t : ℝ, (m : ℝ) + 1 < t ∧ t ∉ S ∪
      (fun t : ℝ => 1 / t) ⁻¹' S := by
    by_contra! h
    let f := fun x : ℝ => Real.exp x + ((m : ℝ) + 1)
    have hf : Function.Injective f := fun x y hxy =>
      Real.exp_injective (add_right_cancel hxy)
    have hall : (univ : Set ℝ).Countable := by
      apply (hbad.preimage hf).mono
      intro x _
      exact h (f x) (by dsimp [f]; linarith [Real.exp_pos x])
    exact not_countable (α := ℝ) (Set.countable_univ_iff.mp hall)
  choose r hr hnot using hchoose
  refine ⟨r, hr, fun m => ?_⟩
  have h₁ : (Q : Measure E) {z | e z = 1 / r m} = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp (fun h => hnot m (Or.inr h)))
  have h₂ : (Q : Measure E) {z | e z = r m} = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp (fun h => hnot m (Or.inl h)))
  exact (ae_iff.mpr (by simpa only [not_not] using h₁)).and
    (ae_iff.mpr (by simpa only [not_not] using h₂))

private theorem tendsto_bounded_test {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (hPQ : Tendsto P atTop (𝓝 Q)) {g : E → ℝ} (hg : Measurable g)
    (hc : ∀ᵐ z ∂(Q : Measure E), ContinuousAt g z) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ z, ‖g z‖ ≤ M) :
    Tendsto (fun n => ∫ z, g z ∂(P n : Measure E)) atTop
      (𝓝 (∫ z, g z ∂(Q : Measure E))) := by
  let f : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => max (-M) (min M t)) (by fun_prop) M (fun t => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  have hfg (z : E) : f (g z) = g z := by
    have hz := abs_le.mp (by simpa only [Real.norm_eq_abs] using hb z)
    change max (-M) (min M (g z)) = g z
    rw [min_eq_right hz.2, max_eq_right hz.1]
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (BGW.Probability.tendsto_map_of_ae_continuousAt hPQ (fun _ => hg.aemeasurable) hc) f
  simpa only [ProbabilityMeasure.toMeasure_map,
    integral_map hg.aemeasurable f.continuous.aestronglyMeasurable, hfg] using ht

private theorem cutoff_test_limit {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (hPQ : Tendsto P atTop (𝓝 Q)) {e f : E → ℝ} (he : Continuous e) (hf : Continuous f)
    {C : ℝ} (hC : 0 ≤ C) (hfb : ∀ z, ‖f z‖ ≤ C)
    {l u : ℝ} {g : ℝ → ℝ} (hg : Measurable g)
    (hgc : ContinuousOn g (Icc l u))
    (hne : ∀ᵐ z ∂(Q : Measure E), e z ≠ l ∧ e z ≠ u) :
    Tendsto (fun n => ∫ z in e ⁻¹' Icc l u, f z * g (e z) ∂(P n : Measure E)) atTop
      (𝓝 (∫ z in e ⁻¹' Icc l u, f z * g (e z) ∂(Q : Measure E))) := by
  let A := e ⁻¹' Icc l u
  let G := fun z => f z * (Icc l u).indicator g (e z)
  have hA : MeasurableSet A := he.measurable measurableSet_Icc
  have hrewrite (ν : Measure E) :
      ∫ z in A, f z * g (e z) ∂ν = ∫ z, G z ∂ν := by
    rw [← integral_indicator hA]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    by_cases hz : e z ∈ Icc l u <;> simp [G, A, hz]
  change Tendsto (fun n => ∫ z in A, f z * g (e z) ∂(P n : Measure E)) atTop
    (𝓝 (∫ z in A, f z * g (e z) ∂(Q : Measure E)))
  simp only [hrewrite]
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (continuous_norm.comp_continuousOn hgc)
  refine tendsto_bounded_test hPQ (g := G)
    (hf.measurable.mul ((hg.indicator measurableSet_Icc).comp he.measurable))
    ?_ (mul_nonneg hC (le_max_right M 0)) ?_
  · filter_upwards [hne] with z hz
    apply hf.continuousAt.mul
    change ContinuousAt ((Icc l u).indicator g ∘ e) z
    refine ContinuousAt.comp ?_ he.continuousAt
    by_cases hz' : e z ∈ Icc l u
    · have hmem : Icc l u ∈ 𝓝 (e z) :=
        mem_of_superset (Ioo_mem_nhds (lt_of_le_of_ne hz'.1 hz.1.symm)
          (lt_of_le_of_ne hz'.2 hz.2)) Ioo_subset_Icc_self
      exact (hgc.continuousAt hmem).congr
        (by filter_upwards [hmem] with x hx using (indicator_of_mem hx g).symm)
    · have hmem := isClosed_Icc.isOpen_compl.mem_nhds hz'
      exact continuousAt_const.congr
        (by filter_upwards [hmem] with x hx using (indicator_of_notMem hx g).symm)
  · intro z
    by_cases hz : e z ∈ Icc l u
    · rw [show G z = f z * g (e z) by simp [G, hz], norm_mul]
      exact mul_le_mul (hfb z) ((hM (mem_image_of_mem _ hz)).trans (le_max_left _ _))
        (norm_nonneg _) hC
    · simp [G, hz, mul_nonneg hC (le_max_right M 0)]

private theorem remove_cutoff {E : Type*} [MeasurableSpace E]
    {P : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E} {A : ℕ → Set E}
    (hA : ∀ m, MeasurableSet (A m))
    (hfull : ∀ᵐ z ∂(Q : Measure E), ∀ᶠ m in atTop, z ∈ A m)
    (hmass : ∀ m, Tendsto (fun n => (P n : Measure E).real (A m)) atTop
      (𝓝 ((Q : Measure E).real (A m))))
    {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z, ‖f z‖ ≤ C)
    (hcut : ∀ m, Tendsto (fun n => ∫ z in A m, f z ∂(P n : Measure E)) atTop
      (𝓝 (∫ z in A m, f z ∂(Q : Measure E)))) :
    Tendsto (fun n => ∫ z, f z ∂(P n : Measure E)) atTop
      (𝓝 (∫ z, f z ∂(Q : Measure E))) := by
  have hremainder (ν : ProbabilityMeasure E) (m : ℕ) :
      ‖(∫ z, f z ∂(ν : Measure E)) - ∫ z in A m, f z ∂(ν : Measure E)‖ ≤
        C * (1 - (ν : Measure E).real (A m)) := by
    have hi : Integrable f (ν : Measure E) :=
      Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hb)
    rw [← integral_add_compl (hA m) hi, add_sub_cancel_left,
      ← show (ν : Measure E).real (A m)ᶜ = 1 - (ν : Measure E).real (A m) by
        rw [measureReal_compl (hA m)]; simp [Measure.real]]
    exact norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _) (ae_of_all _ hb)
  have hQmass : Tendsto (fun m => (Q : Measure E).real (A m)) atTop (𝓝 1) := by
    have ht : Tendsto (fun m => ∫ z, (A m).indicator (fun _ => (1 : ℝ)) z ∂(Q : Measure E))
        atTop (𝓝 (∫ _ : E, (1 : ℝ) ∂(Q : Measure E))) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      · exact fun m => (measurable_const.indicator (hA m)).aestronglyMeasurable
      · exact integrable_const _
      · intro m
        exact ae_of_all _ fun z => by by_cases hz : z ∈ A m <;> simp [hz]
      · filter_upwards [hfull] with z hz
        exact tendsto_const_nhds.congr' (hz.mono fun _ hm => (indicator_of_mem hm _).symm)
    simpa [integral_indicator_one, hA, Measure.real] using ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (4 * (C + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨m, hm⟩ := (hQmass.eventually (Ioi_mem_nhds (show 1 - δ < 1 by linarith))).exists
  have hPn := (hmass m).eventually (Ioi_mem_nhds (show
      1 - δ < (Q : Measure E).real (A m) from hm))
  filter_upwards [hPn, (Metric.tendsto_nhds.mp (hcut m)) (ε / 2) (half_pos hε)]
    with n hn hdiff
  rw [dist_eq_norm] at hdiff ⊢
  have hsmall : C * δ ≤ ε / 4 := by
    dsimp [δ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 4 * (C + 1))]
    nlinarith
  have htail (ν : ProbabilityMeasure E) (hν : 1 - δ < (ν : Measure E).real (A m)) :=
    (hremainder ν m).trans
      (le_trans (mul_le_mul_of_nonneg_left
        (show 1 - (ν : Measure E).real (A m) ≤ δ by linarith) hC) hsmall)
  have hQtail := htail Q hm
  have hPtail := htail (P n) hn
  simp only [Real.norm_eq_abs] at hQtail hPtail hdiff ⊢
  linarith [abs_sub_le (∫ z, f z ∂(P n : Measure E))
      (∫ z in A m, f z ∂(P n : Measure E)) (∫ z, f z ∂(Q : Measure E)),
    abs_sub_le (∫ z in A m, f z ∂(P n : Measure E))
      (∫ z in A m, f z ∂(Q : Measure E)) (∫ z, f z ∂(Q : Measure E)),
    abs_sub_comm (∫ z in A m, f z ∂(Q : Measure E)) (∫ z, f z ∂(Q : Measure E))]

private theorem setIntegral_density {E : Type*} [MeasurableSpace E]
    {ν : Measure E} {w f : E → ℝ} (hw : Measurable w) (hnn : ∀ᵐ z ∂ν, 0 ≤ w z)
    (A : Set E) (hA : MeasurableSet A) :
    ∫ z in A, f z ∂ν.withDensity (fun z => ENNReal.ofReal (w z)) =
      ∫ z in A, f z * w z ∂ν := by
  rw [← integral_indicator hA, integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun z => ENNReal.ofReal (w z)) from ENNReal.measurable_ofReal.comp hw)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [hnn] with z hz
  rw [ENNReal.toReal_ofReal hz, smul_eq_mul]
  by_cases h : z ∈ A <;> simp [h, mul_comm]

private theorem cutoff_replace_weight {E : Type*} [MeasurableSpace E]
    {P R : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    {w : ℕ → E → ℝ} {g f : E → ℝ} {A : Set E} (hA : MeasurableSet A)
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hfb : ∀ z, ‖f z‖ ≤ C)
    (hw : ∀ n, Measurable (w n)) (hwn : ∀ n z, 0 ≤ w n z) (hg : Measurable g)
    (hgb : ∃ K : ℝ, ∀ z ∈ A, ‖g z‖ ≤ K)
    (hP : ∀ᶠ n in atTop, (P n : Measure E) =
      (R n : Measure E).withDensity (fun z => ENNReal.ofReal (w n z)))
    (hunif : ∀ η > 0, ∀ᶠ n in atTop, ∀ᵐ z ∂(R n : Measure E),
      z ∈ A → |w n z - g z| ≤ η)
    (hlim : Tendsto (fun n => ∫ z in A, f z * g z ∂(R n : Measure E)) atTop
      (𝓝 (∫ z in A, f z ∂(Q : Measure E)))) :
    Tendsto (fun n => ∫ z in A, f z ∂(P n : Measure E)) atTop
      (𝓝 (∫ z in A, f z ∂(Q : Measure E))) := by
  obtain ⟨K, hK⟩ := hgb
  have herr : Tendsto (fun n => (∫ z in A, f z ∂(P n : Measure E)) -
      ∫ z in A, f z * g z ∂(R n : Measure E)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η := ε / (2 * (C + 1))
    have hη : 0 < η := by dsimp [η]; positivity
    filter_upwards [hP, hunif η hη] with n hn huni
    have hwi : Integrable (fun z => f z * w n z) (R n : Measure E) := by
      have hi : Integrable f (P n : Measure E) :=
        Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hfb)
      rw [hn, integrable_withDensity_iff (show Measurable (fun z => ENNReal.ofReal (w n z))
        from ENNReal.measurable_ofReal.comp (hw n))
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
      simpa only [ENNReal.toReal_ofReal (hwn n _)] using hi
    have hgi : IntegrableOn (fun z => f z * g z) A (R n : Measure E) := by
      apply Integrable.of_bound (hf.mul hg).aestronglyMeasurable (C * max K 0)
      exact (ae_restrict_iff' hA).mpr (ae_of_all _ fun z hz => by
        change ‖f z * g z‖ ≤ C * max K 0
        rw [norm_mul]
        exact mul_le_mul (hfb z) ((hK z hz).trans (le_max_left _ _)) (norm_nonneg _) hC)
    rw [Real.dist_eq, sub_zero, hn, setIntegral_density (hw n) (ae_of_all _ (hwn n)) A hA,
      ← integral_sub hwi.integrableOn hgi, ← Real.norm_eq_abs]
    have hbnd : ‖∫ z in A, (f z * w n z - f z * g z) ∂(R n : Measure E)‖ ≤
        C * η * (R n : Measure E).real A := by
      apply norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _)
      refine (ae_restrict_iff' hA).mpr (huni.mono fun z hz hza => ?_)
      rw [← mul_sub, norm_mul, Real.norm_eq_abs (w n z - g z)]
      exact mul_le_mul (hfb z) (hz hza) (abs_nonneg _) hC
    have hm : (R n : Measure E).real A ≤ 1 := by
      simpa [Measure.real] using (measureReal_mono (μ := (R n : Measure E)) (subset_univ A))
    refine hbnd.trans_lt ((mul_le_mul_of_nonneg_left hm (mul_nonneg hC hη.le)).trans_lt ?_)
    rw [mul_one]
    dsimp [η]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 2 * (C + 1))]
    nlinarith
  simpa only [sub_add_cancel, zero_add] using herr.add hlim

private abbrev PairSpace (a : ℝ≥0) := D (a : ℝ) ℝ × C(Icc (0 : ℝ) (a : ℝ), ℝ)

private theorem gamma_density {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) {b : ℝ≥0}
    (hb : b ∈ Ioo (0 : ℝ≥0) 1) :
    (((excLaw θ).map (restrictPair hb.2.le)) : Measure (PairSpace b)) =
      (tailExcLaw θ b : Measure (PairSpace b)).withDensity
        (fun z => ENNReal.ofReal (gammaA θ b (endValue b z.1))) := by
  ext A hA
  let F : PairSpace b → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hA
  have hw : Measurable (fun z : PairSpace b => ENNReal.ofReal (gammaA θ b (endValue b z.1))) :=
    (measurable_gammaA_evalEnd θ b).comp measurable_fst
  let w := fun z : PairSpace b => ENNReal.ofReal (gammaA θ b (endValue b z.1))
  have hG : Measurable (fun z => F z * w z) := hF.mul hw
  have ht := congrArg ProbabilityMeasure.toMeasure (tailExcLaw_map_restrictPair θ hb.2.le)
  have heq : (∫⁻ z, F z ∂((excLaw θ).map (restrictPair hb.2.le)).toMeasure) =
      ∫⁻ z, F z * w z ∂(tailExcLaw θ b).toMeasure := by
    calc
      _ = ∫⁻ z, F (restrictPair hb.2.le z) ∂(excLaw θ).toMeasure :=
        lintegral_map hF (measurable_restrictPair hb.2.le)
      _ = ∫⁻ z, F (restrictPair hb.2.le z) * w (restrictPair hb.2.le z)
          ∂(tailExcLaw θ 1).toMeasure := lintegral_gamma_identity hθ b hb F hF
      _ = ∫⁻ z, F z * w z ∂((tailExcLaw θ 1).map (restrictPair hb.2.le)).toMeasure :=
        (lintegral_map hG (measurable_restrictPair hb.2.le)).symm
      _ = _ := by rw [ht]
  rw [withDensity_apply _ hA]
  have hleft := lintegral_indicator_one (μ := (((excLaw θ).map
    (restrictPair hb.2.le)) : Measure (PairSpace b))) hA
  rw [← hleft]
  change (∫⁻ z, F z ∂((excLaw θ).map (restrictPair hb.2.le)).toMeasure) = _
  rw [heq, ← lintegral_indicator hA]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ A <;> simp [F, w, hz]

private noncomputable def weightedPair {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B) {b : ℝ≥0} (hb : b ∈ Ioo (0 : ℝ≥0) 1) (n : ℕ) :
    ProbabilityMeasure (PairSpace b) := by
  classical
  by_cases hn : Admissible μ n
  · let Q := (tailPairLaw μ B n b : Measure (PairSpace b))
    let w := fun z : PairSpace b => ENNReal.ofReal (prefixWeightFn μ B n b z.1)
    refine ⟨Q.withDensity w, ⟨?_⟩⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hm := congrArg (fun ν : Measure (D (b : ℝ) ℝ) => ν univ)
      (exactWalkPrefixLaw_eq_withDensity h hn b hb)
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hm
    have hfst : ((tailPairLaw μ B n b).map Prod.fst).toMeasure =
        (PathTail.tailWalkPrefixLaw μ B n b).toMeasure :=
      congrArg ProbabilityMeasure.toMeasure (tailPairLaw_map_fst μ B n b)
    rw [← hfst, ProbabilityMeasure.toMeasure_map] at hm
    have hW : Measurable (fun x : D (b : ℝ) ℝ => ENNReal.ofReal (prefixWeightFn μ B n b x)) :=
      ENNReal.measurable_ofReal.comp (measurable_prefixWeightFn μ B n b)
    exact (lintegral_map (μ := Q) hW (measurable_fst (α := D (b : ℝ) ℝ))).symm.trans hm.symm
  · exact tailPairLaw μ B n b

private theorem weightedPair_toMeasure {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B) {b : ℝ≥0} (hb : b ∈ Ioo (0 : ℝ≥0) 1)
    {n : ℕ} (hn : Admissible μ n) :
    (weightedPair h hb n : Measure (PairSpace b)) =
      (tailPairLaw μ B n b : Measure (PairSpace b)).withDensity
        (fun z => ENNReal.ofReal (prefixWeightFn μ B n b z.1)) := by
  simp [weightedPair, hn]

private theorem tendsto_weightedPair {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B) (hap : Attraction.Aperiodic μ)
    {b : ℝ≥0} (hb : b ∈ Ioo (0 : ℝ≥0) 1) :
    Tendsto (weightedPair h hb) atTop (𝓝 ((excLaw θ).map (restrictPair hb.2.le))) := by
  let R := fun n => tailPairLaw μ B n b
  let T := tailExcLaw θ b
  let Q := (excLaw θ).map (restrictPair hb.2.le)
  let e := fun z : PairSpace b => endValue b z.1
  let g := gammaA θ (b : ℝ)
  let w := fun n (z : PairSpace b) => prefixWeightFn μ B n b z.1
  have he : Continuous e :=
    (lipschitzWith_one_eval_right (E := ℝ) b.coe_nonneg).continuous.comp continuous_fst
  have hg : Measurable g := (measurable_gammaA θ).comp (measurable_const.prodMk measurable_id)
  have hw (n : ℕ) : Measurable (w n) :=
    (measurable_prefixWeightFn μ B n b).comp measurable_fst
  have hwn (n : ℕ) (z : PairSpace b) : 0 ≤ w n z := prefixWeightFn_nonneg μ B n b z.1
  have hRT : Tendsto R atTop (𝓝 T) := tendsto_tailPairLaw h hb.1
  have hQ : (Q : Measure (PairSpace b)) = (T : Measure (PairSpace b)).withDensity
      (fun z => ENNReal.ofReal (g (e z))) := gamma_density h.alpha_mem hb
  have hpos : ∀ᵐ z ∂(T : Measure (PairSpace b)), 0 < e z := by
    have hh := ae_evalEnd_pos_tailPrefix h.alpha_mem b hb
    have hfst : (T : Measure (PairSpace b)).map Prod.fst = tailPrefix θ b :=
      congrArg ProbabilityMeasure.toMeasure (tailExcLaw_map_fst θ b)
    rw [← hfst] at hh
    exact ae_of_ae_map measurable_fst.aemeasurable hh
  have hgn : ∀ᵐ z ∂(T : Measure (PairSpace b)), 0 ≤ g (e z) :=
    hpos.mono fun _ hz => gammaA_nonneg h.alpha_mem hb.2 hz
  have hgE : Measurable (fun z => g (e z)) := hg.comp he.measurable
  have hQpos : ∀ᵐ z ∂(Q : Measure (PairSpace b)), 0 < e z := by
    rw [hQ, ae_withDensity_iff (show Measurable (fun z => ENNReal.ofReal (g (e z)))
      from ENNReal.measurable_ofReal.comp hgE)]
    exact hpos.mono fun _ hz _ => hz
  have hadm : ∀ᶠ n in atTop, Admissible μ n :=
    eventually_atTop.mpr (Attraction.sizeProb_ne_zero_eventually h hap)
  have hP := hadm.mono (fun _ hn => weightedPair_toMeasure h hb hn)
  obtain ⟨r, hr, hnull⟩ := cutoffs T he.measurable
  let A := fun m => e ⁻¹' Icc (1 / r m) (r m)
  have hA (m : ℕ) : MeasurableSet (A m) := he.measurable measurableSet_Icc
  have hrTop : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun m => by linarith [hr m]) tendsto_natCast_atTop_atTop
  have hfull : ∀ᵐ z ∂(Q : Measure (PairSpace b)), ∀ᶠ m in atTop, z ∈ A m := by
    filter_upwards [hQpos] with z hz
    have hlo := (hrTop.const_div_atTop (1 : ℝ)).eventually (Iio_mem_nhds hz)
    have hhi := hrTop.eventually (eventually_ge_atTop (e z))
    filter_upwards [hlo, hhi] with m hm₁ hm₂
    exact ⟨hm₁.le, hm₂⟩
  have hfixed (m : ℕ) {f : PairSpace b → ℝ} (hf : Continuous f)
      {C : ℝ} (hC : 0 ≤ C) (hfb : ∀ z, ‖f z‖ ≤ C) :
      Tendsto (fun n => ∫ z in A m, f z ∂(weightedPair h hb n : Measure (PairSpace b)))
        atTop (𝓝 (∫ z in A m, f z ∂(Q : Measure (PairSpace b)))) := by
    have hr₁ : 1 < r m := by linarith [hr m, Nat.cast_nonneg (α := ℝ) m]
    have hl := one_div_pos.mpr (zero_lt_one.trans hr₁)
    have hlu : 1 / r m ≤ r m :=
      (one_div_le_one_div_of_le (zero_lt_one : (0 : ℝ) < 1) hr₁.le).trans (by simpa using hr₁.le)
    have hgc := gamma_continuousOn h.alpha_mem (show (b : ℝ) < 1 from hb.2) hl
      (u := r m)
    have hgb : ∃ K : ℝ, ∀ z ∈ A m, ‖g (e z)‖ ≤ K := by
      obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image
        (continuous_norm.comp_continuousOn hgc)
      exact ⟨K, fun z hz => hK (mem_image_of_mem _ hz)⟩
    refine cutoff_replace_weight (hA m) hf.measurable hC hfb hw hwn hgE
      hgb hP ?_ ?_
    · intro η hη
      filter_upwards [hadm, weight_uniform_on_interval h hb hl hlu hη] with n hn huni
      have hh := ae_latticeGood_tailWalkPrefixLaw h hn b hb
      have hfst : (R n : Measure (PairSpace b)).map Prod.fst =
          (PathTail.tailWalkPrefixLaw μ B n b : Measure (D (b : ℝ) ℝ)) :=
        congrArg ProbabilityMeasure.toMeasure (tailPairLaw_map_fst μ B n b)
      rw [← hfst] at hh
      exact (ae_of_ae_map measurable_fst.aemeasurable hh).mono
        fun z hz hza => huni hn z.1 hza hz
    · rw [hQ, setIntegral_density hgE hgn (A m) (hA m)]
      exact cutoff_test_limit hRT he hf hC hfb hg hgc (hnull m)
  -- The constant test identifies the mass of each truncation window.
  have hmass (m : ℕ) : Tendsto (fun n => (weightedPair h hb n : Measure (PairSpace b)).real (A m))
      atTop (𝓝 ((Q : Measure (PairSpace b)).real (A m))) := by
    simpa [Measure.real] using hfixed m (f := fun _ => 1) continuous_const
      (show (0 : ℝ) ≤ 1 by norm_num) (fun _ => norm_one.le)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro F
  exact remove_cutoff hA hfull hmass F.continuous.measurable (norm_nonneg F)
    F.norm_coe_le_norm (fun m => hfixed m F.continuous (norm_nonneg F) F.norm_coe_le_norm)

private theorem tendsto_height_monotone {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B) (hap : Attraction.Aperiodic μ)
    {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) :
    Tendsto (fun n => exactHeightLaw μ B n a) atTop (𝓝 (excHeightPrefixLaw θ a ha.2.le)) := by
  -- The last interpolated height can use vertex ⌊an⌋ + 1.
  let b : ℝ≥0 := (a + 1) / 2
  have hab : a < b := by
    change (a : ℝ) < (b : ℝ)
    dsimp [b]
    linarith [show (a : ℝ) < 1 from ha.2]
  have hb : b ∈ Ioo (0 : ℝ≥0) 1 := by
    refine ⟨ha.1.trans hab, ?_⟩
    change (b : ℝ) < 1
    dsimp [b]
    linarith [show (a : ℝ) < 1 from ha.2]
  let p := fun z : PairSpace b => (restrictPair hab.le z).2
  have hp : Continuous p :=
    (ContinuousMap.continuous_precomp
      ⟨Set.inclusion (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hab.le)),
        continuous_inclusion _⟩).comp continuous_snd
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (weightedPair h hb) _ (tendsto_weightedPair h hap hb) hp
  have htgt : ((excLaw θ).map (restrictPair hb.2.le)).map p =
      excHeightPrefixLaw θ a ha.2.le := by
    apply Subtype.ext
    change ((excLaw θ).toMeasure.map (restrictPair hb.2.le)).map p = _
    erw [Measure.map_map hp.measurable (measurable_restrictPair hb.2.le)]
    rfl
  rw [htgt] at ht
  have hbuffer : ∀ᶠ n : ℕ in atTop, ⌊(a : ℝ) * n⌋₊ + 1 ≤ ⌊(b : ℝ) * n⌋₊ := by
    have hgap : 0 < (b : ℝ) - a := sub_pos.mpr hab
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (1 / ((b : ℝ) - a)))] with n hn
    apply Nat.le_floor
    have hfloor := Nat.floor_le (mul_nonneg a.coe_nonneg (Nat.cast_nonneg n))
    have hh := (div_le_iff₀ hgap).mp hn
    push_cast
    nlinarith
  apply ht.congr'
  filter_upwards [hbuffer, eventually_atTop.mpr (Attraction.sizeProb_ne_zero_eventually h hap)]
    with n hn hadm
  apply Subtype.ext
  change (weightedPair h hb n).toMeasure.map p =
    (exactTreeLaw μ n : Measure LocallyFinite.Tree).map (treeHeightPath B n a)
  have heq := exactPairLaw_eq_map_withDensity h hadm hab.le hb hn
  change ((exactTreeLaw μ n : Measure LocallyFinite.Tree).map (treePairPath B n a)) =
    ((tailPairLaw μ B n b : Measure (PairSpace b)).withDensity _).map
      (restrictPair hab.le) at heq
  change (weightedPair h hb n).toMeasure.map (Prod.snd ∘ restrictPair hab.le) = _
  rw [weightedPair_toMeasure h hb hadm, ← Measure.map_map measurable_snd
    (measurable_restrictPair hab.le), ← heq,
    Measure.map_map measurable_snd (measurable_treePairPath B n a)]
  rfl

private theorem treeHeightPath_scale (B B' : ℕ → ℝ) (n : ℕ) (hB' : B' n ≠ 0)
    (a : ℝ≥0) (τ : LocallyFinite.Tree) :
    treeHeightPath B n a τ = (B n / B' n) • treeHeightPath B' n a τ := by
  ext t
  simp only [treeHeightPath, dite_eq_left (continuous_treeHeightLin τ),
    ContinuousMap.smul_apply, smul_eq_mul]
  change B n / n * treeHeightLin τ ((n : ℝ) * (t : ℝ)) =
    (B n / B' n) * (B' n / n * treeHeightLin τ ((n : ℝ) * (t : ℝ)))
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp [hB', hn']

/-- The height prefix converges by truncating the prefix density and removing the cutoff. -/
theorem lemma4_truncation {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hμ : MainAssumptions μ θ) (hB : IsNorming μ θ B) {a : ℝ≥0}
    (ha : a ∈ Ioo (0 : ℝ≥0) 1) :
    Tendsto (fun n => exactHeightLaw μ B n a) atTop (𝓝 (excHeightPrefixLaw θ a ha.2.le)) := by
  obtain ⟨B', h, hratio⟩ := norming_bridge hμ.critical (nondegenerate hμ) hB
  let P := fun n => exactHeightLaw μ B' n a
  let Q := excHeightPrefixLaw θ a ha.2.le
  let c := fun n => B n / B' n
  let E := C(Icc (0 : ℝ) (a : ℝ), ℝ)
  have hP : Tendsto P atTop (𝓝 Q) := tendsto_height_monotone h hμ.aperiodic ha
  have hconst (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n =>
      (P n : Measure E).real {z : E | ε < dist (c n) (1 : ℝ)}) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Metric.tendsto_nhds.mp hratio ε hε] with n hn
    have hs : {z : E | ε < dist (c n) (1 : ℝ)} = ∅ := by
      ext z
      simpa only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, c] using hn.le
    rw [hs, measureReal_empty]
  have hjoint := BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error P
    (X := fun _ (x : E) => x) (Y := fun n (_ : E) => c n)
    (fun _ => measurable_id) (fun _ => measurable_const) (by
      refine hP.congr' (Eventually.of_forall fun n => ?_)
      apply Subtype.ext
      exact (Measure.map_id' (μ := (P n).toMeasure)).symm) hconst
  have hpair (d : ℝ) : Measurable (fun x : E => (x, d)) := by fun_prop
  have hs : Continuous (fun z : E × ℝ => z.2 • z.1) :=
    continuous_snd.smul continuous_fst
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hjoint hs
  have hQ : (Q.map (fun x : E => (x, (1 : ℝ)))).map
      (fun z : E × ℝ => z.2 • z.1) = Q := by
    apply Subtype.ext
    change (Q.toMeasure.map (fun x : E => (x, (1 : ℝ)))).map
      (fun z : E × ℝ => z.2 • z.1) = Q.toMeasure
    rw [Measure.map_map hs.measurable (hpair _)]
    simp [Function.comp_def]
  rw [hQ] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply Subtype.ext
  change ((P n).toMeasure.map (fun x : E => (x, c n))).map (fun z : E × ℝ => z.2 • z.1) =
    (exactTreeLaw μ n : Measure LocallyFinite.Tree).map (treeHeightPath B n a)
  rw [Measure.map_map hs.measurable (hpair _)]
  change ((exactTreeLaw μ n : Measure LocallyFinite.Tree).map (treeHeightPath B' n a)).map
    (fun x : E => c n • x) = _
  rw [Measure.map_map (by fun_prop) (measurable_treeHeightPath B' n a)]
  congr 1
  funext τ
  exact (treeHeightPath_scale B B' n (h.pos n hn).ne' a τ).symm

end DuquesneTheorem.Lemma4
