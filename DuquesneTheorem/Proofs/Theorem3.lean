/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import DuquesneTheorem.Defs
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Theorem 3 from convergence of the height prefixes -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology BGW BGW.StableTrees
open StableTrees.DiscreteForest StableTrees.TailPair StableTrees.ExactContour
open scoped NNReal ENNReal Classical

namespace DuquesneTheorem

private theorem nondegenerate_of_assumptions {μ : PMF ℕ} {θ : ℝ}
    (hμ : MainAssumptions μ θ) : μ 1 ≠ 1 := by
  intro h
  have hz (j : ℕ) (hj : j ≠ 1) : μ j = 0 := by
    rw [μ.apply_eq_zero_iff, (μ.apply_eq_one_iff 1).mp h]
    exact fun hj' => hj (Set.mem_singleton_iff.mp hj')
  rcases hμ.domain with ⟨_, hp, _⟩ | ⟨L, hL, heq⟩
  · have hv : offspringVariance μ = 0 := by
      unfold offspringVariance
      suffices hh : (fun j : ℕ => ENNReal.ofReal (((j : ℝ) - 1) ^ 2) * μ j) = 0 by rw [hh]; simp
      funext j
      by_cases hj : j = 1
      · subst j
        simp
      · simp [hz j hj]
    rw [hv] at hp
    exact (lt_irrefl _ hp)
  · obtain ⟨j, hjL, hj⟩ := ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        hL.2.2.1 |>.and (eventually_ge_atTop 2)).exists
    have htail : μ.toMeasure (Ici j) = 0 := by
      rw [μ.toMeasure_apply_eq_zero_iff measurableSet_Ici]
      rw [Set.disjoint_left]
      exact fun k hk hk' => (PMF.mem_support_iff _ _).mp hk (hz k (by
        have : j ≤ k := hk'
        omega))
    have hh := heq j (by omega)
    rw [htail, ENNReal.toReal_zero] at hh
    exact (mul_pos (Real.rpow_pos_of_pos (by positivity : 0 < (j : ℝ)) _) hjL).ne' hh.symm

open BGW.Probability.RandomWalk BGW.Probability.RealWalk in
private theorem isStableAttracted_of_isRealStableAttracted
    {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) :
    Attraction.IsStableAttracted (stepLaw μ) θ 0 B := by
  refine ⟨hB.index_mem, ?_, (stableLaw θ : Measure ℝ), inferInstance, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp hB.pos
    exact ⟨N, hN⟩
  · intro lam hlam
    exact integral_exp_neg_mul_stableLaw hB.index_mem hlam.le
  · intro f
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hB.converges) f
    refine h.congr' ?_
    filter_upwards [] with n
    have hmap : (scaledSumLaw (realOffspringStepLaw μ) B n : Measure ℝ) =
        (BGW.Probability.RandomWalk.intWalk (stepLaw μ) n).map (fun z : ℤ => (z : ℝ) / B n) := by
      change Measure.map (fun x : ℝ => x / B n)
        (sumLaw (castLaw (stepLaw μ)) n : Measure ℝ) = _
      rw [sumLaw_castLaw, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [hmap]
    simp

open BGW.Probability.RandomWalk in
private theorem exists_stableDomain_norming_ratio {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) :
    ∃ B' : ℕ → ℝ, StableDomain μ θ B' ∧
      Tendsto (fun n => B n / B' n) atTop (𝓝 1) := by
  have hatt := isStableAttracted_of_isRealStableAttracted hB
  have hmean : BGW.Probability.RandomWalk.mean (stepLaw μ) = 0 := Attraction.mean_stepLaw hc
  have hattm : Attraction.IsStableAttracted (stepLaw μ) θ
      (BGW.Probability.RandomWalk.mean (stepLaw μ)) B := by
    rwa [hmean]
  have hcanm := Attraction.Norming.locallimit_i (stepLaw μ)
    (Attraction.stepLaw_lt_neg_one μ) (Attraction.integrable_stepLaw hc) ⟨B, hattm⟩
  have hmono := (Attraction.Norming.locallimit_ii (stepLaw μ)
    (Attraction.stepLaw_lt_neg_one μ) (Attraction.integrable_stepLaw hc) ⟨B, hattm⟩).1
  have hcan : Attraction.IsStableAttracted (stepLaw μ) θ 0
      (Attraction.norming (stepLaw μ) θ) := by
    rwa [hmean] at hcanm
  obtain ⟨B', hEq, hdom⟩ := hcan.exists_stableDomain hc hne hmono
  refine ⟨B', hdom, ?_⟩
  have hratio := Attraction.TransformConvergence.norming_ratio_tendsto_one
    (stepLaw μ) hatt hcan
  apply hratio.congr'
  filter_upwards [hEq] with n hn
  rw [hn]

private theorem compact_oscillation {I : Set ℝ} [CompactSpace I]
    (K : Set C(I, ℝ)) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g ∈ K, ∀ s t : I,
      |(s : ℝ) - t| ≤ δ → |g s - g t| ≤ ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have heval : Continuous (fun p : K × I => p.1.val p.2) := by fun_prop
  obtain ⟨η, hη, hbound⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous heval) ε hε
  refine ⟨η / 2, half_pos hη, ?_⟩
  intro g hg s t hst
  have hd : dist ((⟨g, hg⟩ : K), s) ((⟨g, hg⟩ : K), t) < η := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq]
    exact hst.trans_lt (half_lt_self hη)
  exact (show |g s - g t| < ε by simpa only [Real.dist_eq] using hbound hd).le

/-- On a compact set of larger height prefixes, the contour/height error vanishes uniformly. -/
private theorem prefix_error_on_compact {B : ℕ → ℝ}
    (hB : Tendsto B atTop atTop)
    (hratio : Tendsto (fun n => B n / (n : ℝ)) atTop (𝓝 0)) {a a' : ℝ≥0} (haa' : a < a') (ha' : a' < 1)
    (K : Set C(Icc (0 : ℝ) (a' : ℝ), ℝ)) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : PlaneTree, t.size = n → treeHeightPath B n a' t.toLocallyFinite ∈ K →
      contourHeightError B n a t.toLocallyFinite ≤ ε := by
  obtain ⟨M, hM, hbound⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨δ, hδ, hosc⟩ := compact_oscillation K hK (show 0 < ε / 3 by positivity)
  let b : ℝ := ((a : ℝ) + a') / 2
  have hab : (a : ℝ) < b := by dsimp [b]; exact_mod_cast (show a < (a + a') / 2 by
    change (a : ℝ) < ((a : ℝ) + a') / 2; linarith [show (a : ℝ) < a' from haa'])
  have hba' : b < a' := by dsimp [b]; linarith [show (a : ℝ) < a' from haa']
  have hb0 : 0 ≤ b := a.coe_nonneg.trans hab.le
  have haR : (a' : ℝ) < 1 := ha'
  have hb1 : b < 1 := hba'.trans (show (a' : ℝ) < 1 from ha')
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hB.eventually (eventually_gt_atTop 0),
    hnR.eventually_ge_atTop (2 / ((a' : ℝ) - b)),
    hnR.eventually_ge_atTop (2 / (b - a)),
    hnR.eventually_ge_atTop (1 / δ),
    hB.eventually_ge_atTop (M / (b - a)),
    hB.eventually_ge_atTop (M / (2 * δ)),
    hratio.eventually_le_const
      (show 0 < ε / 3 by positivity)] with n hn hBn hnA hnGap hnδ hBM hBδ hsmall
  intro t ht hmem
  have hn0 : 0 < n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  have hc : 0 < B n / n := div_pos hBn hnpos
  let m := ⌊b * n⌋₊
  have hmlo : (m : ℝ) ≤ b * n := Nat.floor_le (by positivity)
  have hmhi : b * n < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmA : (m : ℝ) + 1 ≤ a' * n := by
    have hh := (div_le_iff₀ (sub_pos.mpr hba')).mp hnA
    nlinarith
  have hmSize : m + 1 ≤ t.size := by
    rw [ht]
    have : (m : ℝ) + 1 ≤ n := hmA.trans (by nlinarith)
    exact_mod_cast this
  have hg (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ (a' : ℝ) * n) :
      B n / n * t.heightLin x = treeHeightPath B n a' t.toLocallyFinite
        ⟨x / n, div_nonneg hx0 hnpos.le, (div_le_iff₀ hnpos).mpr hx⟩ := by
    rw [treeHeightPath_toLocallyFinite]
    congr 2
    field_simp
  have hval (j : ℕ) (hj : (j : ℝ) ≤ (a' : ℝ) * n) :
      B n / n * (t.heightSeq j : ℝ) ≤ M := by
    rw [← PlaneTree.heightLin_natCast, hg j (Nat.cast_nonneg _) hj]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸
      ContinuousMap.norm_coe_le_norm _ _).trans (hbound _ hmem))
  have hmval := hval m (by linarith)
  have hbuf : ∀ u : ℝ, 0 ≤ u → u ≤ (a : ℝ) * n →
      2 * u + (t.heightSeq m : ℝ) ≤ 2 * m := by
    intro u _ hu
    have hh := (div_le_iff₀ (sub_pos.mpr hab)).mp hnGap
    have hhB := (div_le_iff₀ (sub_pos.mpr hab)).mp hBM
    have hhH : (t.heightSeq m : ℝ) ≤ (b - a) * n := by
      apply (mul_le_mul_iff_right₀ hBn).mp
      have hv : B n * (t.heightSeq m : ℝ) ≤ M * n := by
        exact (div_le_iff₀ hnpos).mp (by simpa only [div_mul_eq_mul_div] using hmval)
      have hhBn := mul_le_mul_of_nonneg_right hhB hnpos.le
      nlinarith
    nlinarith
  let : Nonempty (Icc (0 : ℝ) (a : ℝ)) := ⟨⟨0, le_rfl, a.coe_nonneg⟩⟩
  apply ciSup_le
  intro s
  rw [treeContourLin_toLocallyFinite]
  have hhlin : treeHeightLin t.toLocallyFinite ((n : ℝ) * s) =
      t.heightLin ((n : ℝ) * s) := by
    rw [treeHeightLin, dite_eq_left t.finiteVertices_toLocallyFinite]
    change (PlaneTree.equivFiniteVertices.symm (PlaneTree.equivFiniteVertices t)).heightLin _ = _
    rw [Equiv.symm_apply_apply]
  rw [hhlin, ← mul_sub, abs_mul, abs_of_pos hc]
  have hu0 : 0 ≤ (n : ℝ) * (s : ℝ) := mul_nonneg hnpos.le s.property.1
  have hu : (n : ℝ) * (s : ℝ) ≤ (a : ℝ) * n := by nlinarith [s.property.2]
  have huM : (n : ℝ) * (s : ℝ) ≤ (m : ℝ) + 1 := by
    have hh := (div_le_iff₀ (sub_pos.mpr hab)).mp hnGap
    nlinarith
  have hω : 1 ≤ (n : ℝ) * δ := by
    have hh := (div_le_iff₀ hδ).mp hnδ
    nlinarith
  have hhalf (j : ℕ) (hj : j ≤ m) : (t.heightSeq j : ℝ) / 2 ≤ (n : ℝ) * δ := by
    have hjR : (j : ℝ) ≤ m := by exact_mod_cast hj
    have hh := hval j (by linarith)
    have hH : B n * (t.heightSeq j : ℝ) ≤ M * n := by
      exact (div_le_iff₀ hnpos).mp (by simpa only [div_mul_eq_mul_div] using hh)
    have hBδ' := (div_le_iff₀ (by positivity : 0 < 2 * δ)).mp hBδ
    nlinarith [hBn]
  have hmod (x y : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ (m : ℝ) + 1)
      (hy0 : 0 ≤ y) (hy : y ≤ (m : ℝ) + 1) (hxy : |x - y| ≤ (n : ℝ) * δ) :
      |t.heightLin x - t.heightLin y| ≤ (ε / 3) / (B n / n) := by
    let sx : Icc (0 : ℝ) (a' : ℝ) :=
      ⟨x / n, div_nonneg hx0 hnpos.le, (div_le_iff₀ hnpos).mpr (hx.trans hmA)⟩
    let sy : Icc (0 : ℝ) (a' : ℝ) :=
      ⟨y / n, div_nonneg hy0 hnpos.le, (div_le_iff₀ hnpos).mpr (hy.trans hmA)⟩
    have hd : |(sx : ℝ) - sy| ≤ δ := by
      change |x / n - y / n| ≤ δ
      rw [← sub_div, abs_div, abs_of_pos hnpos]
      exact (div_le_iff₀ hnpos).mpr (by nlinarith)
    have hh := hosc _ hmem sx sy hd
    rw [← hg x hx0 (hx.trans hmA), ← hg y hy0 (hy.trans hmA),
      ← mul_sub, abs_mul, abs_of_pos hc] at hh
    exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hh)
  have hh := PlaneTree.contourLin_two_mul_sub_heightLin_le_prefix t hu0 huM hmSize
    (hbuf _ hu0 hu) hω hhalf hmod
  have hmule := mul_le_mul_of_nonneg_left hh hc.le
  have hid : (B n / n) * (2 * ((ε / 3) / (B n / n)) + 1) =
      2 * (ε / 3) + B n / n := by field_simp [hBn.ne', hnpos.ne']
  rw [hid] at hmule
  simpa only [mul_assoc] using hmule.trans
    (show 2 * (ε / 3) + B n / n ≤ ε by linarith)



private theorem error_of_compact {S : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [CompleteSpace S] [SecondCountableTopology S] {μ : PMF ℕ}
    (had : ∀ᶠ n in atTop, Admissible μ n)
    {X : ℕ → LocallyFinite.Tree → S} (hX : ∀ n, Measurable (X n))
    {ν : ProbabilityMeasure S}
    (hconv : Tendsto (fun n => (exactTreeLaw μ n).map (X n)) atTop (𝓝 ν))
    (E : ℕ → LocallyFinite.Tree → ℝ)
    (hbound : ∀ (K : Set S), IsCompact K → ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ t : PlaneTree, t.size = n → X n t.toLocallyFinite ∈ K → E n t.toLocallyFinite ≤ ε) :
    ∀ ε > 0, Tendsto (fun n => (exactTreeLaw μ n : Measure LocallyFinite.Tree).real
      {τ | ε < E n τ}) atTop (𝓝 0) := by
  let P n := (exactTreeLaw μ n).map (X n)
  have hc : IsCompact (insert ν (range P)) := hconv.isCompact_insert_range
  have ht := isTightMeasureSet_of_isCompact_closure
    (S := insert ν (range P)) (by rw [hc.isClosed.closure_eq]; exact hc)
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨K, hK, hprob⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal (η / 2)) (ENNReal.ofReal_pos.mpr (half_pos hη))
  filter_upwards [had, hbound K hK ε hε] with n hn hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsize : ∀ᵐ τ ∂(exactTreeLaw μ n : Measure LocallyFinite.Tree),
      τ ∈ LocallyFinite.sizeEvent n := by
    rw [exactTreeLaw_toMeasure μ n hn]
    exact ae_cond_mem (LocallyFinite.measurableSet_sizeEvent _)
  have hsub : {τ | ε < E n τ} ≤ᵐ[(exactTreeLaw μ n : Measure LocallyFinite.Tree)]
      {τ | X n τ ∉ K} := by
    filter_upwards [hsize] with τ hτ hbad
    intro hmem
    obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).mpr hτ.1
    exact (not_le_of_gt hbad) (hb t ((LocallyFinite.toLocallyFinite_mem_sizeEvent_iff t n).mp hτ) hmem)
  have hp := hprob ((P n : ProbabilityMeasure S) : Measure S) (by
    exact ⟨P n, mem_insert_of_mem _ (mem_range_self n), rfl⟩)
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hX n) hK.measurableSet.compl] at hp
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono_ae hsub).trans hp)
  rw [ENNReal.toReal_ofReal (half_pos hη).le] at hr
  exact hr.trans_lt (half_lt_self hη)

private theorem prefix_contour_convergence {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (had : ∀ᶠ n in atTop, Admissible μ n)
    (hB : Tendsto B atTop atTop)
    (hratio : Tendsto (fun n => B n / (n : ℝ)) atTop (𝓝 0))
    (hL4 : ∀ a : ℝ≥0, ∀ ha : a ∈ Ioo (0 : ℝ≥0) 1,
      Tendsto (fun n => exactHeightLaw μ B n a) atTop (𝓝 (excHeightPrefixLaw θ a ha.2.le)))
    (a : ℝ≥0) (ha : a ∈ Ioo (0 : ℝ≥0) 1) :
    Tendsto (fun n => (exactTreeLaw μ n).map (treeContourPath B n a)) atTop
      (𝓝 (excHeightPrefixLaw θ a ha.2.le)) := by
  let a' : ℝ≥0 := (a + 1) / 2
  have haa' : a < a' := by
    change (a : ℝ) < (a' : ℝ)
    dsimp [a']
    linarith [show (a : ℝ) < 1 from ha.2]
  have ha' : a' ∈ Ioo (0 : ℝ≥0) 1 := by
    refine ⟨ha.1.trans haa', ?_⟩
    change (a' : ℝ) < 1
    dsimp [a']
    linarith [show (a : ℝ) < 1 from ha.2]
  have herr := error_of_compact had (fun n => measurable_treeHeightPath B n a')
    (hL4 a' ha') (fun n => contourHeightError B n a)
    (fun K hK ε hε => prefix_error_on_compact hB hratio haa' ha'.2 K hK hε)
  apply BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability (fun n => exactTreeLaw μ n)
    (fun n => measurable_treeContourPath B n a) (fun n => measurable_treeHeightPath B n a)
    _ (hL4 a ha)
  simpa only [contourHeightError_eq_dist] using herr

private noncomputable def halfTime : ℝ≥0 := 1 / 2

private theorem halfTime_mem : halfTime ∈ Ioo (0 : ℝ≥0) 1 := by
  norm_num [halfTime]

private def initialExceed (δ ε : ℝ) : Set C(Icc (0 : ℝ) (halfTime : ℝ), ℝ) :=
  {g | ∃ x : Icc (0 : ℝ) (halfTime : ℝ), (x : ℝ) ≤ δ ∧ ε < |g x|}

private theorem initialExceed_measurable (δ ε : ℝ) : MeasurableSet (initialExceed δ ε) := by
  apply IsOpen.measurableSet
  have he : initialExceed δ ε =
      ⋃ x : {x : Icc (0 : ℝ) (halfTime : ℝ) // (x : ℝ) ≤ δ},
        {g : C(Icc (0 : ℝ) (halfTime : ℝ), ℝ) | ε < |g x.val|} := by
    ext g
    simp [initialExceed]
  rw [he]
  exact isOpen_iUnion fun x => isOpen_lt continuous_const (continuous_eval_const x.val).abs

private theorem contour_at_zero (B : ℕ → ℝ) (n : ℕ) (τ : LocallyFinite.Tree) :
    treeContourPath B n halfTime τ ⟨0, le_rfl, halfTime.coe_nonneg⟩ = 0 := by
  rw [treeContourPath, dite_eq_left (continuous_treeContourLin _)]
  change B n / n * treeContourLin τ (2 * (n : ℝ) * 0) = 0
  rw [mul_zero, treeContourLin]
  split_ifs
  · rw [← Nat.cast_zero (R := ℝ), PlaneTree.contourLin_natCast, PlaneTree.contourAt_zero]
    simp
  · simp

private theorem initial_contour_small {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hconv : Tendsto (fun n => (exactTreeLaw μ n).map (treeContourPath B n halfTime)) atTop
      (𝓝 (excHeightPrefixLaw θ halfTime halfTime_mem.2.le)))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, δ ≤ (halfTime : ℝ) ∧ ∀ n,
      (exactTreeLaw μ n : Measure LocallyFinite.Tree).real
        ((treeContourPath B n halfTime) ⁻¹' initialExceed δ ε) ≤ η := by
  let P n := (exactTreeLaw μ n).map (treeContourPath B n halfTime)
  let ν := excHeightPrefixLaw θ halfTime halfTime_mem.2.le
  have hc : IsCompact (insert ν (range P)) := hconv.isCompact_insert_range
  have ht := isTightMeasureSet_of_isCompact_closure
    (S := insert ν (range P)) (by rw [hc.isClosed.closure_eq]; exact hc)
  obtain ⟨K, hK, hp⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  obtain ⟨d, hd, hosc⟩ := compact_oscillation K hK hε
  let δ := min d (halfTime : ℝ)
  refine ⟨δ, lt_min hd (by norm_num [halfTime]), min_le_right _ _, fun n => ?_⟩
  have hsub : (treeContourPath B n halfTime) ⁻¹' initialExceed δ ε ⊆
      {τ | treeContourPath B n halfTime τ ∉ K} := by
    rintro τ ⟨x, hx, hbad⟩ hmem
    have hh := hosc _ hmem x ⟨0, le_rfl, halfTime.coe_nonneg⟩
      (by change |(x : ℝ) - 0| ≤ d
          simpa only [sub_zero, abs_of_nonneg x.property.1] using hx.trans (min_le_left _ _))
    rw [contour_at_zero, sub_zero] at hh
    exact (not_le_of_gt hbad) hh
  have hpK := hp ((P n : ProbabilityMeasure _) : Measure _)
    (by exact ⟨P n, mem_insert_of_mem _ (mem_range_self n), rfl⟩)
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_treeContourPath B n halfTime)
    hK.measurableSet.compl] at hpK
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hpK)
  simpa only [Measure.real, ENNReal.toReal_ofReal hη.le] using hr

private theorem terminal_reflection (B : ℕ → ℝ) {n : ℕ} (t : PlaneTree) (ht : t.size = n)
    {δ ε : ℝ} (hδ : δ ≤ (halfTime : ℝ)) (hε : 0 < ε)
    (hbad : ∃ x : Icc (0 : ℝ) 1, 1 - δ ≤ (x : ℝ) ∧
      ε < |B n / n * treeContourLin t.toLocallyFinite (2 * (n : ℝ) * (x : ℝ))|) :
    treeContourPath B n halfTime (treeMirror t.toLocallyFinite) ∈ initialExceed δ ε := by
  obtain ⟨x, hx, hbad⟩ := hbad
  rw [treeContourLin_toLocallyFinite] at hbad
  have hn : (0 : ℝ) < n := by rw [← ht]; exact_mod_cast PlaneTree.size_pos t
  have hN : ((2 * (t.size - 1) : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
    rw [Nat.cast_mul, Nat.cast_sub (by have := PlaneTree.size_pos t; omega), ht]
    norm_num
    ring
  have htime : 2 * (n : ℝ) * (x : ℝ) < 2 * (n : ℝ) - 2 := by
    by_contra hnot
    have hh := PlaneTree.contourLin_of_end_le t (s := 2 * (n : ℝ) * (x : ℝ))
      (by rw [hN]; exact le_of_not_gt hnot)
    rw [hh, mul_zero, abs_zero] at hbad
    linarith
  let y : ℝ := (2 * (n : ℝ) - 2 - 2 * n * (x : ℝ)) / (2 * n)
  have hy0 : 0 ≤ y := div_nonneg (by linarith) (by positivity)
  have hyδ : y ≤ δ := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mpr
    have hh := mul_le_mul_of_nonneg_left hx hn.le
    nlinarith
  let s : Icc (0 : ℝ) (halfTime : ℝ) := ⟨y, hy0, hyδ.trans hδ⟩
  refine ⟨s, hyδ, ?_⟩
  rw [treeMirror_toLocallyFinite, treeContourPath_toLocallyFinite]
  have hys : 2 * (n : ℝ) * (s : ℝ) = 2 * (n : ℝ) - 2 - 2 * n * (x : ℝ) := by
    dsimp [s, y]
    field_simp
  have hsizeR : 2 * ((t.size : ℝ) - 1) = 2 * (n : ℝ) - 2 := by rw [ht]; ring
  rw [hys, PlaneTree.contourLin_mirror t (by linarith)
    (by rw [hsizeR]; nlinarith [x.property.1]), hsizeR,
    show 2 * (n : ℝ) - 2 - (2 * n - 2 - 2 * n * (x : ℝ)) =
      2 * n * (x : ℝ) by ring]
  exact hbad

private theorem terminal_contour_small {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (had : ∀ᶠ n in atTop, Admissible μ n)
    (hconv : Tendsto (fun n => (exactTreeLaw μ n).map (treeContourPath B n halfTime)) atTop
      (𝓝 (excHeightPrefixLaw θ halfTime halfTime_mem.2.le))) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, δ ≤ (halfTime : ℝ) ∧ ∀ᶠ n in atTop,
      (exactTreeLaw μ n : Measure LocallyFinite.Tree).real
        {τ | ∃ t : Icc (0 : ℝ) 1, 1 - δ ≤ (t : ℝ) ∧
          ε < |B n / n * treeContourLin τ (2 * (n : ℝ) * (t : ℝ))|} ≤ η := by
  obtain ⟨δ, hδ, hδhalf, hp⟩ := initial_contour_small hconv hε hη
  refine ⟨δ, hδ, hδhalf, ?_⟩
  filter_upwards [had] with n hn
  let A := (treeContourPath B n halfTime) ⁻¹' initialExceed δ ε
  have hA : MeasurableSet A := (initialExceed_measurable _ _).preimage
    (measurable_treeContourPath B n halfTime)
  have hsize : ∀ᵐ τ ∂(exactTreeLaw μ n : Measure LocallyFinite.Tree),
      τ ∈ LocallyFinite.sizeEvent n := by
    rw [exactTreeLaw_toMeasure μ n hn]
    exact ae_cond_mem (LocallyFinite.measurableSet_sizeEvent _)
  have hsub : {τ | ∃ t : Icc (0 : ℝ) 1, 1 - δ ≤ (t : ℝ) ∧
      ε < |B n / n * treeContourLin τ (2 * (n : ℝ) * (t : ℝ))|} ≤ᵐ[
      (exactTreeLaw μ n : Measure LocallyFinite.Tree)] treeMirror ⁻¹' A := by
    filter_upwards [hsize] with τ hτ hbad
    obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).mpr hτ.1
    exact terminal_reflection B t
      ((LocallyFinite.toLocallyFinite_mem_sizeEvent_iff t n).mp hτ) hδhalf hε hbad
  have hmap : (exactTreeLaw μ n : Measure LocallyFinite.Tree) (treeMirror ⁻¹' A) =
      (exactTreeLaw μ n : Measure LocallyFinite.Tree) A := by
    rw [← Measure.map_apply measurable_treeMirror hA]
    exact congrArg (fun P : ProbabilityMeasure LocallyFinite.Tree => P.toMeasure A)
      (map_treeMirror_exactTreeLaw μ n)
  have hle := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  rw [hmap] at hle
  exact hle.trans (hp n)

local notation "TimeOne" => Set.Elem (Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ))

private noncomputable def extendAt (a : ℝ≥0) (g : C(Icc (0 : ℝ) (a : ℝ), ℝ)) :
    C(TimeOne, ℝ) :=
  g.comp ⟨fun t => ⟨min (t : ℝ) a, le_min t.property.1 a.coe_nonneg, min_le_right _ _⟩,
    by fun_prop⟩

private theorem continuous_extendAt (a : ℝ≥0) : Continuous (extendAt a) :=
  ContinuousMap.continuous_precomp _

private noncomputable def stopAt (a : ℝ≥0) (ha : a ≤ 1) (g : C(TimeOne, ℝ)) :
    C(TimeOne, ℝ) :=
  extendAt a (g.comp ⟨Set.inclusion (Icc_subset_Icc_right (show (a : ℝ) ≤ 1 from ha)),
    continuous_inclusion _⟩)

private theorem continuous_stopAt (a : ℝ≥0) (ha : a ≤ 1) : Continuous (stopAt a ha) :=
  (continuous_extendAt a).comp (ContinuousMap.continuous_precomp _)

private theorem tendsto_stopAt {a : ℕ → ℝ≥0} (ha : ∀ j, a j ≤ 1)
    (hatop : Tendsto (fun j => (a j : ℝ)) atTop (𝓝 1)) (g : C(TimeOne, ℝ)) :
    Tendsto (fun j => stopAt (a j) (ha j) g) atTop (𝓝 g) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) (ε / 2) (half_pos hε)
  have he := hatop.eventually (lt_mem_nhds (show 1 - δ < 1 by linarith))
  rw [eventually_atTop] at he
  obtain ⟨N, hN⟩ := he
  refine ⟨N, ?_⟩
  intro j hj
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (ContinuousMap.dist_le (half_pos hε).le).mpr
  intro t
  apply (hosc (show dist
    (⟨min (t : ℝ) (a j), le_min t.property.1 (a j).coe_nonneg,
      (min_le_left _ _).trans t.property.2⟩ : TimeOne) t < δ from ?_)).le
  rw [Subtype.dist_eq, Real.dist_eq]
  change |min (t : ℝ) (a j) - (t : ℝ)| < δ
  rw [abs_of_nonpos (sub_nonpos.mpr (min_le_left _ _))]
  have hh := hN j hj
  rcases le_total (t : ℝ) (a j) with ht | ht
  · rw [min_eq_left ht]
    linarith
  · rw [min_eq_right ht]
    have ht1 : (t : ℝ) ≤ 1 := t.property.2
    linarith only [hh, ht1]

private theorem tendsto_map_stopAt (ν : ProbabilityMeasure C(TimeOne, ℝ))
    {a : ℕ → ℝ≥0} (ha : ∀ j, a j ≤ 1)
    (hatop : Tendsto (fun j => (a j : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun j => ν.map (stopAt (a j) (ha j))) atTop (𝓝 ν) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro F
  simp_rw [ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_stopAt _ _).measurable.aemeasurable
      F.continuous.aestronglyMeasurable]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
  · intro j
    exact (F.continuous.comp (continuous_stopAt _ _)).aestronglyMeasurable
  · exact integrable_const _
  · intro j
    exact ae_of_all _ fun g => F.norm_coe_le_norm _
  · exact ae_of_all _ fun g => F.continuous.continuousAt.tendsto.comp (tendsto_stopAt ha
    hatop g)

private theorem contour_convergence {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (had : ∀ᶠ n in atTop, Admissible μ n)
    (hprefix : ∀ a : ℝ≥0, ∀ ha : a ∈ Ioo (0 : ℝ≥0) 1,
      Tendsto (fun n => (exactTreeLaw μ n).map (treeContourPath B n a)) atTop
        (𝓝 (excHeightPrefixLaw θ a ha.2.le))) :
    Tendsto (fun n => (exactTreeLaw μ n).map (treeContourPath B n 1)) atTop
      (𝓝 ((excLaw θ).map Prod.snd)) := by
  let a : ℕ → ℝ≥0 := fun j => ⟨1 - 1 / ((j : ℝ) + 2), by
    have hj := Nat.cast_nonneg (α := ℝ) j
    have hd : (0 : ℝ) < j + 2 := by positivity
    exact sub_nonneg.mpr ((div_le_one hd).mpr (by linarith))⟩
  have ha (j : ℕ) : a j ∈ Ioo (0 : ℝ≥0) 1 := by
    have hj := Nat.cast_nonneg (α := ℝ) j
    have hd : (0 : ℝ) < j + 2 := by positivity
    constructor
    · change (0 : ℝ) < 1 - 1 / ((j : ℝ) + 2)
      exact sub_pos.mpr ((div_lt_one hd).mpr (by linarith))
    · change 1 - 1 / ((j : ℝ) + 2) < 1
      exact sub_lt_self _ (by positivity)
  have hatop : Tendsto (fun j => (a j : ℝ)) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_atTop_add_const_right atTop (2 : ℝ)
        tendsto_natCast_atTop_atTop).const_div_atTop (1 : ℝ))
    change Tendsto (fun j : ℕ => 1 - 1 / ((j : ℝ) + 2)) atTop (𝓝 1)
    simpa only [sub_zero] using hh
  let ν := (excLaw θ).map Prod.snd
  let Z j := ν.map (stopAt (a j) (ha j).2.le)
  apply BGW.Probability.tendsto_of_tendsto_approx (fun n => exactTreeLaw μ n)
    (S := C(TimeOne, ℝ))
    (X := fun j n τ => extendAt (a j) (treeContourPath B n (a j) τ))
    (Z := Z) (fun n => measurable_treeContourPath B n 1)
    (fun j n => (continuous_extendAt _).measurable.comp
      (measurable_treeContourPath B n (a j)))
  · intro j
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (hprefix (a j) (ha j)) (continuous_extendAt (a j))
    convert ht using 1
    · funext n
      apply Subtype.ext
      exact (Measure.map_map (continuous_extendAt _).measurable
        (measurable_treeContourPath B n (a j))).symm
    · congr 1
      apply Subtype.ext
      let π : Skorokhod.D (1 : ℝ) ℝ × C(TimeOne, ℝ) → C(TimeOne, ℝ) := Prod.snd
      let ρ : Skorokhod.D (1 : ℝ) ℝ × C(TimeOne, ℝ) → C(Icc (0 : ℝ) (a j : ℝ), ℝ) :=
        fun p => (restrictPair (ha j).2.le p).2
      have hπ : Measurable π := measurable_snd
      have hρ : Measurable ρ := measurable_snd.comp (measurable_restrictPair _)
      change ((excLaw θ).toMeasure.map π).map (stopAt (a j) (ha j).2.le) =
        ((excLaw θ).toMeasure.map ρ).map (extendAt (a j))
      have haj : a j ≤ 1 := (ha j).2.le
      calc
        _ = (excLaw θ).toMeasure.map (stopAt (a j) haj ∘ π) :=
          Measure.map_map (continuous_stopAt _ _).measurable hπ
        _ = (excLaw θ).toMeasure.map (extendAt (a j) ∘ ρ) := rfl
        _ = _ := (Measure.map_map (continuous_extendAt _).measurable hρ).symm
  · exact tendsto_map_stopAt ν (fun j => (ha j).2.le) hatop
  · intro ε hε
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨d, hd, _, hterminal⟩ := terminal_contour_small had (hprefix halfTime halfTime_mem)
      (show 0 < ε / 4 by positivity) (half_pos hη)
    obtain ⟨J, hJ⟩ := eventually_atTop.mp
      (hatop.eventually (lt_mem_nhds (show 1 - d < 1 by linarith)))
    refine ⟨J, fun j hj => ?_⟩
    let A n := {τ | ε ≤ dist (extendAt (a j) (treeContourPath B n (a j) τ))
      (treeContourPath B n 1 τ)}
    let m n := (exactTreeLaw μ n : Measure LocallyFinite.Tree).real (A n)
    change dist (limsup m atTop) 0 < η
    have hnn : 0 ≤ limsup m atTop :=
      le_limsup_of_frequently_le (Frequently.of_forall fun _ => measureReal_nonneg)
        (isBoundedUnder_of ⟨1, fun _ => measureReal_le_one⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    apply lt_of_le_of_lt _ (half_lt_self hη)
    apply limsup_le_of_le (Filter.isCoboundedUnder_le_of_le atTop fun _ => measureReal_nonneg)
    filter_upwards [hterminal] with n hn
    refine (measureReal_mono (s₂ := {τ | ∃ t : TimeOne, 1 - d ≤ (t : ℝ) ∧
        ε / 4 < |B n / n * treeContourLin τ (2 * (n : ℝ) * (t : ℝ))|}) ?_).trans hn
    intro τ hbad
    by_contra ht
    let g := treeContourPath B n 1 τ
    have hsmall (x : TimeOne) (hx : 1 - d ≤ (x : ℝ)) : |g x| ≤ ε / 4 := by
      apply le_of_not_gt
      intro hx'
      exact ht ⟨x, hx, by
        simpa only [g, treeContourPath, dite_eq_left (continuous_treeContourLin _),
          ContinuousMap.coe_mk] using hx'⟩
    have hdist : dist (extendAt (a j) (treeContourPath B n (a j) τ)) g ≤ ε / 2 := by
      apply (ContinuousMap.dist_le (half_pos hε).le).mpr
      intro x
      let y : TimeOne :=
        ⟨min (x : ℝ) (a j), le_min x.property.1 (a j).coe_nonneg,
          (min_le_left _ _).trans x.property.2⟩
      have hyval : extendAt (a j) (treeContourPath B n (a j) τ) x = g y := by
        simp only [extendAt, ContinuousMap.comp_apply, ContinuousMap.coe_mk, g, y,
          treeContourPath, dite_eq_left (continuous_treeContourLin _)]
      rw [hyval]
      by_cases hx : (x : ℝ) ≤ a j
      · have : y = x := Subtype.ext (min_eq_left hx)
        simpa only [this, dist_self] using (half_pos hε).le
      · have hy : (y : ℝ) = a j := min_eq_right (le_of_not_ge hx)
        rw [Real.dist_eq]
        have hb : |g y - g x| ≤ |g y| + |g x| := by
          simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (g y) 0 (g x)
        have h1 := hsmall y (by rw [hy]; exact (hJ j hj).le)
        have h2 := hsmall x ((hJ j hj).le.trans (le_of_not_ge hx))
        linarith
    have he : ε ≤ dist (extendAt (a j) (treeContourPath B n (a j) τ)) g := hbad
    linarith

/-- First-visit times, with the final time at the root after the contour traversal. -/
private def visitTime (t : PlaneTree) (i : ℕ) : ℕ :=
  if i < t.size then 2 * i - t.heightSeq i else 2 * (t.size - 1)

private theorem visitTime_le (t : PlaneTree) (i : ℕ) : visitTime t i ≤ 2 * i := by
  unfold visitTime
  split_ifs <;> omega

private theorem next_visit_exists (t : PlaneTree) {s : ℝ}
    (hs : s < visitTime t t.size) :
    ∃ i : ℕ, s < (visitTime t (i + 1) : ℝ) := by
  refine ⟨t.size - 1, ?_⟩
  rwa [Nat.sub_add_cancel (PlaneTree.size_pos t)]

/-- The index of the last first visit, totalized by the size on the zero extension. -/
private noncomputable def contourClock (t : PlaneTree) (s : ℝ) : ℕ :=
  if h : s < visitTime t t.size then Nat.find (next_visit_exists t h) else t.size

private theorem contourClock_spec (t : PlaneTree) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < visitTime t t.size) :
    contourClock t s < t.size ∧ (visitTime t (contourClock t s) : ℝ) ≤ s ∧
      s < (visitTime t (contourClock t s + 1) : ℝ) := by
  rw [contourClock, dite_eq_left hs]
  have hsize := PlaneTree.size_pos t
  have hlast : s < (visitTime t (t.size - 1 + 1) : ℝ) := by
    rwa [Nat.sub_add_cancel hsize]
  have hfind := Nat.find_min' (next_visit_exists t hs) hlast
  refine ⟨by omega, ?_, Nat.find_spec (next_visit_exists t hs)⟩
  generalize he : Nat.find (next_visit_exists t hs) = i
  cases i with
  | zero =>
    have hz : t.heightSeq 0 = 0 := Nat.eq_zero_of_le_zero (PlaneTree.heightSeq_le t 0)
    simpa [visitTime, hsize, hz] using hs0
  | succ i =>
    exact le_of_not_gt (Nat.find_min (next_visit_exists t hs) (by omega : i <
      Nat.find (next_visit_exists t hs)))

private theorem abs_interp_le {w x y r : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hx : |x| ≤ r) (hy : |y| ≤ r) : |(1 - w) * x + w * y| ≤ r := by
  have hw : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  calc
    |(1 - w) * x + w * y| ≤ |(1 - w) * x| + |w * y| := abs_add_le _ _
    _ ≤ (1 - w) * r + w * r := by
      rw [abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg hw0]
      exact add_le_add (mul_le_mul_of_nonneg_left hx hw) (mul_le_mul_of_nonneg_left hy hw0)
    _ = r := by ring

/-- The contour deviation on any first-visit bracket, including the final return. -/
private theorem bracket_deviation (t : PlaneTree) {i : ℕ} (hi : i < t.size) {s : ℝ}
    (hlo : (visitTime t i : ℝ) ≤ s) (hhi : s < visitTime t (i + 1)) :
    |t.contourLin s - t.heightSeq i| ≤ |(t.heightSeq (i + 1) : ℝ) - t.heightSeq i| + 1 := by
  let k := ⌊s⌋₊
  let w := s - (k : ℝ)
  have hs0 : 0 ≤ s := (Nat.cast_nonneg _).trans hlo
  have hlo' : visitTime t i ≤ k := (Nat.le_floor_iff hs0).mpr hlo
  have hhi' : (k : ℝ) < visitTime t (i + 1) := (Nat.floor_le hs0).trans_lt hhi
  have hb₀ : 2 * i - t.heightSeq i ≤ k := by simpa [visitTime, hi] using hlo'
  have hb₁ : k + 1 ≤ 2 * (i + 1) - t.heightSeq (i + 1) := by
    have hh : k < visitTime t (i + 1) := by exact_mod_cast hhi'
    apply (Nat.succ_le_of_lt hh).trans
    unfold visitTime
    split_ifs with h
    · exact le_rfl
    · have he : i + 1 = t.size := by omega
      rw [he, PlaneTree.heightSeq_of_le t le_rfl]
      omega
  have hbound (j : ℕ) (hj₀ : k ≤ j) (hj₁ : j ≤ k + 1) :
      |(t.contourAt j : ℝ) - t.heightSeq i| ≤ |(t.heightSeq (i + 1) : ℝ) - t.heightSeq i| + 1 := by
    exact_mod_cast PlaneTree.contourAt_bracket t hi (hb₀.trans hj₀) (hj₁.trans hb₁)
  have hw0 : 0 ≤ w := sub_nonneg.mpr (Nat.floor_le hs0)
  have hw1 : w ≤ 1 := by dsimp [w, k]; linarith [Nat.lt_floor_add_one s]
  have he : t.contourLin s - t.heightSeq i =
      (1 - w) * ((t.contourAt k : ℝ) - t.heightSeq i) +
        w * ((t.contourAt (k + 1) : ℝ) - t.heightSeq i) := by
    change (1 - w) * (t.contourAt k : ℝ) + w * (t.contourAt (k + 1) : ℝ) - _ = _
    ring
  rw [he]
  exact abs_interp_le hw0 hw1 (hbound k le_rfl (Nat.le_succ k))
    (hbound (k + 1) (Nat.le_succ k) le_rfl)

private theorem visitTime_contour (B : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (t : PlaneTree)
    (ht : t.size = n) {i : ℕ} (hi : i ≤ n) :
    ∃ s : TimeOne, (s : ℝ) = (visitTime t i : ℝ) / (2 * n) ∧
      treeContourPath B n 1 t.toLocallyFinite s = B n / n * t.heightSeq i ∧
      (s : ℝ) ≤ (i : ℝ) / n ∧
      (i : ℝ) / n - (s : ℝ) ≤ (t.heightSeq i : ℝ) / (2 * n) + 1 / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hH := PlaneTree.heightSeq_le t i
  have hv : (visitTime t i : ℝ) ≤ 2 * (i : ℝ) := by exact_mod_cast visitTime_le t i
  have hvn : (visitTime t i : ℝ) ≤ 2 * n := by
    have hiR : (i : ℝ) ≤ n := by exact_mod_cast hi
    linarith
  let s : TimeOne := ⟨(visitTime t i : ℝ) / (2 * n),
    div_nonneg (Nat.cast_nonneg _) (by positivity),
    (div_le_one (by positivity : (0 : ℝ) < 2 * n)).mpr hvn⟩
  refine ⟨s, rfl, ?_, ?_, ?_⟩
  · rw [treeContourPath_toLocallyFinite]
    have hs : 2 * (n : ℝ) * (s : ℝ) = visitTime t i := by dsimp [s]; field_simp
    rw [hs, PlaneTree.contourLin_natCast]
    congr 2
    rcases hi.lt_or_eq with hi | he
    · have hlt : i < t.size := by omega
      exact_mod_cast (show t.contourAt (visitTime t i) = t.heightSeq i by
        simpa [visitTime, hlt] using PlaneTree.contourAt_firstVisit t hlt)
    · subst i
      rw [← ht]
      simp [visitTime, PlaneTree.heightSeq_of_le t le_rfl, PlaneTree.contourAt_end]
  · change (visitTime t i : ℝ) / (2 * n) ≤ (i : ℝ) / n
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n) hnR]
    nlinarith
  · change (i : ℝ) / n - (visitTime t i : ℝ) / (2 * n) ≤ _
    have hlow : 2 * (i : ℝ) - t.heightSeq i - 2 ≤ visitTime t i := by
      unfold visitTime
      split_ifs with h
      · rw [Nat.cast_sub (by omega), Nat.cast_mul]
        norm_num
      · rw [ht, Nat.cast_mul, Nat.cast_sub hn]
        norm_num
        have hie : i = n := by omega
        rw [hie]
        linarith [Nat.cast_nonneg (α := ℝ) (t.heightSeq n)]
    have hh := (div_le_div_iff_of_pos_right (show (0 : ℝ) < 2 * n by positivity)).mpr hlow
    have he (x : ℝ) : (2 * (i : ℝ) - x - 2) / (2 * n) =
        (i : ℝ) / n - x / (2 * n) - 1 / n := by field_simp
    rw [he] at hh
    linarith

/-- On compact sets of normalized contours, the global height/contour error vanishes. -/
private theorem global_error_on_compact {B : ℕ → ℝ}
    (hBtop : Tendsto B atTop atTop)
    (hratio : Tendsto (fun n => B n / (n : ℝ)) atTop (𝓝 0)) (K : Set C(TimeOne, ℝ)) (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : PlaneTree, t.size = n → treeContourPath B n 1 t.toLocallyFinite ∈ K →
      contourHeightError B n 1 t.toLocallyFinite ≤ ε := by
  obtain ⟨M, hM, hbound⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨δ, hδ, hosc⟩ := compact_oscillation K hK (show 0 < ε / 8 by positivity)
  have hclock : Tendsto (fun n : ℕ => 5 / (n : ℝ) + 3 * M / (2 * B n)) atTop (𝓝 0) := by
    have h1 := tendsto_natCast_atTop_atTop.const_div_atTop (5 : ℝ)
    have h2 := (hBtop.const_mul_atTop (by norm_num : (0 : ℝ) <
      2)).const_div_atTop (3 * M)
    simpa only [zero_add] using h1.add h2
  filter_upwards [eventually_ge_atTop 1, hBtop.eventually (eventually_gt_atTop 0),
    hclock.eventually_le_const hδ,
    hratio.eventually_le_const (show 0 < ε / 8 by positivity)] with n hn hB hsmall hscale
  intro t ht hmem
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  let g := treeContourPath B n 1 t.toLocallyFinite
  let r := M / (2 * B n) + 1 / n
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hδBound : 3 * r + 2 * (1 / (n : ℝ)) ≤ δ := by
    calc
      3 * r + 2 * (1 / (n : ℝ)) = 5 / (n : ℝ) + 3 * M / (2 * B n) := by dsimp [r]; ring
      _ ≤ δ := hsmall
  have hvisit (i : ℕ) (hi : i ≤ n) : ∃ v : TimeOne,
      (v : ℝ) = (visitTime t i : ℝ) / (2 * n) ∧
      g v = B n / n * t.heightSeq i ∧ (v : ℝ) ≤ (i : ℝ) / n ∧
      (i : ℝ) / n - (v : ℝ) ≤ r := by
    obtain ⟨v, htime, hv, hvle, hdiff⟩ := visitTime_contour B hn0 t ht hi
    have hheight : B n / n * (t.heightSeq i : ℝ) ≤ M := by
      rw [← hv]
      exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸
        ContinuousMap.norm_coe_le_norm _ _).trans (hbound _ hmem))
    have hdis : (t.heightSeq i : ℝ) / (2 * n) ≤ M / (2 * B n) := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n) (by positivity)]
      have hh := (div_le_iff₀ hnR).mp (show B n * (t.heightSeq i : ℝ) / n ≤ M by
        simpa only [div_mul_eq_mul_div] using hheight)
      nlinarith
    exact ⟨v, htime, hv, hvle, hdiff.trans (add_le_add_left hdis _)⟩
  have hninv : 0 ≤ 1 / (n : ℝ) := by positivity
  have hc : 0 ≤ B n / (n : ℝ) := div_nonneg hB.le hnR.le
  have hclock_compare (s : TimeOne) : let i := contourClock t (2 * (n : ℝ) * s)
      i ≤ n ∧ |(i : ℝ) / n - s| ≤ r + 1 / n ∧
        |g s - B n / n * (t.heightSeq i : ℝ)| ≤ ε / 4 := by
    let u := 2 * (n : ℝ) * (s : ℝ)
    let i := contourClock t u
    change i ≤ n ∧ |(i : ℝ) / n - (s : ℝ)| ≤ r + 1 / n ∧
      |g s - B n / n * (t.heightSeq i : ℝ)| ≤ ε / 4
    by_cases hs : u < visitTime t t.size
    · obtain ⟨hi, hlo, hhi⟩ := contourClock_spec t (mul_nonneg (by positivity) s.property.1) hs
      have hin : i < n := by rwa [ht] at hi
      obtain ⟨v, htime, hv, hva, hnear⟩ := hvisit i hin.le
      obtain ⟨w, _, hw, hwa, hnextNear⟩ := hvisit (i + 1) (by omega)
      have hva' : (v : ℝ) ≤ s := by
        rw [htime]
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mpr (by dsimp [u] at hlo; nlinarith)
      have hnext : u ≤ 2 * ((i : ℝ) + 1) := by
        have hcast : (visitTime t (i + 1) : ℝ) ≤ 2 * ((i : ℝ) + 1) := by
          exact_mod_cast visitTime_le t (i + 1)
        exact hhi.le.trans hcast
      have hstep : ((i + 1 : ℕ) : ℝ) / n = (i : ℝ) / n + 1 / n := by push_cast; rw [add_div]
      have hsb : (s : ℝ) ≤ (i : ℝ) / n + 1 / n := by
        rw [← add_div, le_div_iff₀ hnR]
        dsimp [u] at hnext
        linarith
      refine ⟨hin.le, abs_le.mpr ⟨?_, ?_⟩, ?_⟩
      · linarith only [hr, hsb]
      · linarith only [hnear, hva', hninv]
      -- The rescaled mesh of first-visit times is uniformly small.
      have hmesh : |(w : ℝ) - v| ≤ δ := by
        rw [hstep] at hwa hnextNear
        exact abs_le.mpr ⟨by linarith only [hδBound, hr, hninv, hwa, hnextNear, hva, hnear],
          by linarith only [hδBound, hr, hninv, hwa, hnextNear, hva, hnear]⟩
      have hjump := hosc g hmem w v hmesh
      rw [hw, hv, ← mul_sub, abs_mul, abs_of_nonneg hc] at hjump
      have hbracket := bracket_deviation t hi hlo hhi
      have hscaled := mul_le_mul_of_nonneg_left hbracket hc
      rw [mul_add, mul_one] at hscaled
      have hgs : g s = B n / n * t.contourLin u :=
        treeContourPath_toLocallyFinite B n 1 t s
      rw [hgs, ← mul_sub, abs_mul, abs_of_nonneg hc]
      linarith
    · have hie : i = n := by
        dsimp [i]
        rw [contourClock, dite_eq_right hs, ht]
      have hzero : t.heightSeq n = 0 := PlaneTree.heightSeq_of_le t (by omega)
      have hend : (visitTime t t.size : ℝ) / (2 * n) = 1 - 1 / n := by
        simp only [visitTime, lt_irrefl, ite_false, ht, Nat.cast_mul, Nat.cast_ofNat]
        rw [Nat.cast_sub hn0, Nat.cast_one]
        field_simp
      have hsb : 1 - 1 / (n : ℝ) ≤ (s : ℝ) := by
        rw [← hend, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * n)]
        exact (le_of_not_gt hs).trans_eq (by dsimp [u]; ring)
      have hg0 : g s = 0 := by
        have hv : (visitTime t t.size : ℝ) = (↑(2 * (t.size - 1) : ℕ) : ℝ) := by
          simp [visitTime]
        rw [show g s = B n / n * t.contourLin u from treeContourPath_toLocallyFinite B n 1 t s,
          PlaneTree.contourLin_of_end_le t (by rw [← hv]; exact le_of_not_gt hs), mul_zero]
      rw [hie, div_self hnR.ne', hzero, Nat.cast_zero, mul_zero, hg0, sub_zero, abs_zero]
      have hs1 : (s : ℝ) ≤ 1 := s.property.2
      refine ⟨le_rfl, ?_, by positivity⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hs1)]
      linarith
  have hval (i : ℕ) (hi : i ≤ n) (s : TimeOne)
      (hsi : |(i : ℝ) / n - (s : ℝ)| ≤ 1 / n) :
      |B n / n * (t.heightSeq i : ℝ) - g s| ≤ ε / 2 := by
    let j := contourClock t (2 * (n : ℝ) * s)
    obtain ⟨hj, hjtime, hjerr⟩ := hclock_compare s
    obtain ⟨v, _, hv, hvle, hdiff⟩ := hvisit i hi
    obtain ⟨w, _, hw, hwle, hwdiff⟩ := hvisit j hj
    have hdv := abs_le.mp hsi
    change |(j : ℝ) / n - (s : ℝ)| ≤ r + 1 / n at hjtime
    have hdw := abs_le.mp hjtime
    have hdist : |(v : ℝ) - w| ≤ δ := by
      exact abs_le.mpr
        ⟨by linarith only [hdv.1, hdw.2, hδBound, hvle, hdiff, hwle, hwdiff],
          by linarith only [hdv.2, hdw.1, hδBound, hvle, hdiff, hwle, hwdiff]⟩
    rw [← hv]
    calc
      |g v - g s| ≤ |g v - g w| + |g w - g s| := abs_sub_le _ _ _
      _ ≤ ε / 8 + ε / 4 := by
        apply add_le_add (hosc g hmem v w hdist)
        rw [hw, abs_sub_comm]
        exact hjerr
      _ ≤ ε / 2 := by linarith
  change (⨆ s : TimeOne,
    |B n / n * treeContourLin t.toLocallyFinite (2 * (n : ℝ) * (s : ℝ)) -
      B n / n * treeHeightLin t.toLocallyFinite ((n : ℝ) * (s : ℝ))|) ≤ ε
  let : Nonempty TimeOne := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  apply ciSup_le
  intro s
  rw [treeContourLin_toLocallyFinite]
  have hheight : treeHeightLin t.toLocallyFinite ((n : ℝ) * s) = t.heightLin ((n : ℝ) * s) := by
    rw [treeHeightLin, dite_eq_left t.finiteVertices_toLocallyFinite]
    change (PlaneTree.equivFiniteVertices.symm (PlaneTree.equivFiniteVertices t)).heightLin _ = _
    rw [Equiv.symm_apply_apply]
  rw [hheight]
  have hgs : g s = B n / n * t.contourLin (2 * (n : ℝ) * (s : ℝ)) :=
    treeContourPath_toLocallyFinite B n 1 t s
  rw [← hgs, abs_sub_comm]
  by_cases hs1 : (s : ℝ) = 1
  · rw [hgs, hs1, mul_one, mul_one]
    have hz : t.heightLin (n : ℝ) = 0 := by
      rw [PlaneTree.heightLin_natCast, PlaneTree.heightSeq_of_le t (by omega)]
      norm_num
    have hcont : t.contourLin (2 * (n : ℝ) * (1 : ℝ)) = 0 :=
      PlaneTree.contourLin_of_end_le t (by
        rw [Nat.cast_mul, Nat.cast_sub (by have := PlaneTree.size_pos t; omega), ht]
        norm_num)
    change |B n / n * t.heightLin (n : ℝ) - B n / n * t.contourLin (2 * n)| ≤ ε
    have hcend : t.contourLin (2 * (n : ℝ)) = 0 := by simpa only [mul_one] using hcont
    rw [hz, hcend]
    simpa only [mul_zero, sub_zero, abs_zero] using hε.le
  · let k := ⌊(n : ℝ) * (s : ℝ)⌋₊
    have hns : 0 ≤ (n : ℝ) * (s : ℝ) := mul_nonneg hnR.le s.property.1
    have hk0 : (k : ℝ) ≤ (n : ℝ) * (s : ℝ) := Nat.floor_le hns
    have hk1 : (n : ℝ) * (s : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hslt : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 hs1
    have hklt : k < n := (Nat.floor_lt hns).mpr (by nlinarith [hslt])
    have hki : |(k : ℝ) / n - (s : ℝ)| ≤ 1 / n := by
      have he : (k : ℝ) / n - (s : ℝ) = ((k : ℝ) - n * s) / n := by field_simp
      rw [he, abs_div, abs_of_pos hnR]
      apply (div_le_div_iff_of_pos_right hnR).mpr
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hki' : |((k + 1 : ℕ) : ℝ) / n - (s : ℝ)| ≤ 1 / n := by
      have he : ((k + 1 : ℕ) : ℝ) / n - (s : ℝ) =
          (((k + 1 : ℕ) : ℝ) - n * s) / n := by field_simp
      rw [he, abs_div, abs_of_pos hnR]
      apply (div_le_div_iff_of_pos_right hnR).mpr
      push_cast
      rw [abs_of_nonneg (by linarith)]
      linarith
    have h0 := hval k hklt.le s hki
    have h1 := hval (k + 1) (by omega) s hki'
    let f := (n : ℝ) * (s : ℝ) - k
    have hf0 : 0 ≤ f := by dsimp [f]; linarith
    have hf1 : f ≤ 1 := by dsimp [f]; linarith
    have he : B n / n * t.heightLin ((n : ℝ) * s) - g s =
        (1 - f) * (B n / n * (t.heightSeq k : ℝ) - g s) +
        f * (B n / n * (t.heightSeq (k + 1) : ℝ) - g s) := by
      simp only [PlaneTree.heightLin]
      change B n / n * ((1 - f) * _ + f * _) - g s = _
      ring
    rw [he]
    exact (abs_interp_le hf0 hf1 h0 h1).trans (half_le_self hε.le)

/-- Theorem 3, conditional on the convergence of the strict height prefixes in Lemma 4. -/
theorem theorem3_of_lemma4 {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (hμ : MainAssumptions μ θ)
    (hB : IsNorming μ θ B)
    (hL4 : ∀ a : ℝ≥0, ∀ ha : a ∈ Ioo (0 : ℝ≥0) 1,
      Tendsto (fun n => exactHeightLaw μ B n a) atTop (𝓝 (excHeightPrefixLaw θ a ha.2.le))) :
    (∀ᶠ n in atTop, Admissible μ n) ∧
      Tendsto (fun n => exactHeightContourLaw μ B n) atTop
        (𝓝 ((excLaw θ).map fun p => (p.2, p.2))) := by
  obtain ⟨B', hdom, hnorm⟩ :=
    exists_stableDomain_norming_ratio hμ.critical (nondegenerate_of_assumptions hμ) hB
  have had : ∀ᶠ n in atTop, Admissible μ n :=
    eventually_atTop.mpr (Attraction.sizeProb_ne_zero_eventually hdom hμ.aperiodic)
  have htop := IsRealStableAttracted.tendsto_norming_atTop hB
  have hratio : Tendsto (fun n => B n / (n : ℝ)) atTop (𝓝 0) := by
    have hh := hnorm.mul (Survival.tendsto_B_div_n hdom)
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hBn := hdom.pos n hn
    field_simp
  have hC := contour_convergence had (prefix_contour_convergence had htop hratio hL4)
  have herror := error_of_compact had (fun n => measurable_treeContourPath B n 1)
    hC (fun n => contourHeightError B n 1) (fun K hK ε hε => global_error_on_compact htop hratio K hK hε)
  have hH : Tendsto (fun n => (exactTreeLaw μ n).map (treeHeightPath B n 1)) atTop
      (𝓝 ((excLaw θ).map Prod.snd)) := by
    apply BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability (fun n => exactTreeLaw μ n)
      (fun n => measurable_treeHeightPath B n 1) (fun n => measurable_treeContourPath B n 1)
      _ hC
    intro ε hε
    refine (herror ε hε).congr (fun n => ?_)
    congr 1
    ext τ
    change (ε < contourHeightError B n 1 τ) ↔
      (ε < dist (treeHeightPath B n 1 τ) (treeContourPath B n 1 τ))
    rw [contourHeightError_eq_dist, dist_comm]
  let diag : C(TimeOne, ℝ) → C(TimeOne, ℝ) × C(TimeOne, ℝ) := fun g => (g, g)
  have hd : Continuous diag := continuous_id.prodMk continuous_id
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hH hd
  have hs (n : ℕ) : ((exactTreeLaw μ n).map (treeHeightPath B n 1)).map diag =
      (exactTreeLaw μ n).map (fun τ => (treeHeightPath B n 1 τ, treeHeightPath B n 1 τ)) := by
    apply Subtype.ext
    exact Measure.map_map hd.measurable (measurable_treeHeightPath B n 1)
  have hl : (((excLaw θ).map Prod.snd).map diag) = (excLaw θ).map (fun p => (p.2, p.2)) := by
    apply Subtype.ext
    exact Measure.map_map hd.measurable measurable_snd
  have hdiag : Tendsto (fun n => (exactTreeLaw μ n).map
      (fun τ => (treeHeightPath B n 1 τ, treeHeightPath B n 1 τ))) atTop
      (𝓝 ((excLaw θ).map fun p => (p.2, p.2))) := by
    have hh : Tendsto (fun n => ((exactTreeLaw μ n).map (treeHeightPath B n 1)).map diag)
        atTop (𝓝 (((excLaw θ).map Prod.snd).map diag)) := hmap
    rw [hl] at hh
    exact hh.congr hs
  refine ⟨had, ?_⟩
  apply BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability (fun n => exactTreeLaw μ n)
    (fun n => measurable_heightContourPath B n)
    (fun n => (measurable_treeHeightPath B n 1).prodMk (measurable_treeHeightPath B n 1))
    _ hdiag
  intro ε hε
  refine (herror ε hε).congr (fun n => ?_)
  congr 1
  ext τ
  change (ε < contourHeightError B n 1 τ) ↔
    (ε < dist (treeHeightPath B n 1 τ, treeContourPath B n 1 τ)
      (treeHeightPath B n 1 τ, treeHeightPath B n 1 τ))
  rw [contourHeightError_eq_dist, dist_prod_same_left]

end DuquesneTheorem
