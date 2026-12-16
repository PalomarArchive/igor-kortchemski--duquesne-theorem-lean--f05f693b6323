/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import DuquesneTheorem.Defs
public import DuquesneTheorem.Proofs.Theorem3
public import DuquesneTheorem.Proofs.Lemma4

/-!
# Helpers for `remark3`

Exponential tilting of a supercritical offspring law to a critical law with finite variance.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.StableTrees ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace DuquesneTheorem

private lemma remark3_summable_tilt_power (μ : PMF ℕ) {q : ℝ} (hq : 0 < q)
    (hq₁ : q < 1) (p : ℕ) :
    Summable (fun k : ℕ => (k : ℝ) ^ p * (μ k).toReal * q ^ k) := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq]
  refine (summable_pow_mul_geometric_of_norm_lt_one p hnorm).of_nonneg_of_le
    (fun _ => by positivity) (fun k => ?_)
  have h : (μ k).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one k)
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (pow_nonneg (Nat.cast_nonneg _) _) h) (pow_nonneg hq.le _)

private lemma remark3_summable_tilts (μ : PMF ℕ) {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    Summable (fun k : ℕ => ((Probability.BridgeConvergence.stepWeights μ k : ℝ≥0) : ℝ) * q ^ k) ∧
      Summable (fun k : ℕ => (k : ℝ) *
        ((Probability.BridgeConvergence.stepWeights μ k : ℝ≥0) : ℝ) * q ^ k) := by
  have h0 := remark3_summable_tilt_power μ hq.1 hq.2 0
  have h1 := remark3_summable_tilt_power μ hq.1 hq.2 1
  change (Summable (fun k : ℕ => (μ k).toReal * q ^ k)) ∧
    Summable (fun k : ℕ => (k : ℝ) * (μ k).toReal * q ^ k)
  constructor
  · simpa using h0
  · simpa using h1

private lemma remark3_tsum_pmf_toReal (μ : PMF ℕ) : ∑' k : ℕ, (μ k).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun k => PMF.apply_ne_top μ k), μ.tsum_coe]
  simp

/-- Supercriticality supplies a positive tilt strictly inside `(0, 1)` whose normalized mean is
still greater than one. Only a finite partial mean is needed, so the original mean may be `∞`. -/
private lemma remark3_exists_upper_mean (μ : PMF ℕ)
    (hsup : 1 < ∑' k : ℕ, (k : ℝ≥0∞) * μ k) (h0 : μ 0 ≠ 0) :
    ∃ q ∈ Set.Ioo (0 : ℝ) 1,
      1 < Probability.BridgeConvergence.tiltMean
        (Probability.BridgeConvergence.stepWeights μ) q := by
  rw [ENNReal.tsum_eq_iSup_nat, lt_iSup_iff] at hsup
  obtain ⟨N, hN⟩ := hsup
  let M : ℝ≥0∞ := ∑ k ∈ Finset.range N, (k : ℝ≥0∞) * μ k
  have hMtop : M ≠ ∞ := ENNReal.sum_ne_top.2 fun k _ =>
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (PMF.apply_ne_top μ k)
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp at hN
  let r : ℝ := M.toReal
  have hr1 : 1 < r := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hMtop).2 hN
    simpa [r] using this
  have hr0 : 0 < r := by linarith
  let q : ℝ := r⁻¹ ^ (((N + 1 : ℕ) : ℝ)⁻¹)
  have hq0 : 0 < q := Real.rpow_pos_of_pos (inv_pos.2 hr0) _
  have hq1 : q < 1 := Real.rpow_lt_one (inv_nonneg.2 hr0.le) (inv_lt_one_of_one_lt₀ hr1)
    (inv_pos.2 (by exact_mod_cast Nat.succ_pos N))
  have hqpow : q ^ (N + 1) = r⁻¹ := Real.rpow_inv_natCast_pow (inv_nonneg.2 hr0.le)
    (Nat.succ_ne_zero N)
  have hrq : r⁻¹ < q ^ N := by
    have h := pow_lt_pow_right_of_lt_one₀ hq0 hq1 (Nat.lt_succ_self N)
    rwa [hqpow] at h
  have hqNr : 1 < q ^ N * r := by
    have h := mul_lt_mul_of_pos_right hrq hr0
    rwa [inv_mul_cancel₀ hr0.ne'] at h
  have hrM : r = ∑ k ∈ Finset.range N, (k : ℝ) * (μ k).toReal := by
    dsimp [r, M]
    rw [ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro k _
      simp
    · intro k _
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (PMF.apply_ne_top μ k)
  have hs := remark3_summable_tilts μ ⟨hq0, hq1⟩
  change (Summable (fun k : ℕ => (μ k).toReal * q ^ k)) ∧
    Summable (fun k : ℕ => (k : ℝ) * (μ k).toReal * q ^ k) at hs
  have hnum_lower : q ^ N * r ≤ ∑' k : ℕ, (k : ℝ) * (μ k).toReal * q ^ k := by
    calc
      q ^ N * r = ∑ k ∈ Finset.range N, q ^ N * ((k : ℝ) * (μ k).toReal) := by
        rw [hrM, Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range N, (k : ℝ) * (μ k).toReal * q ^ k := by
        apply Finset.sum_le_sum
        intro k hk
        have hkn : k ≤ N := (Finset.mem_range.mp hk).le
        have hp : q ^ N ≤ q ^ k := pow_right_anti₀ hq0.le hq1.le hkn
        calc
          q ^ N * ((k : ℝ) * (μ k).toReal) = ((k : ℝ) * (μ k).toReal) * q ^ N :=
            mul_comm _ _
          _ ≤ ((k : ℝ) * (μ k).toReal) * q ^ k := mul_le_mul_of_nonneg_left hp
            (mul_nonneg (Nat.cast_nonneg k) ENNReal.toReal_nonneg)
          _ = (k : ℝ) * (μ k).toReal * q ^ k := by rw [mul_assoc]
      _ ≤ _ := hs.2.sum_le_tsum (Finset.range N) (fun k _ => by positivity)
  have hden_le : (∑' k : ℕ, (μ k).toReal * q ^ k) ≤ 1 := by
    have hmass : Summable (fun k : ℕ => (μ k).toReal) :=
      ENNReal.summable_toReal (PMF.tsum_coe_ne_top μ)
    calc
      (∑' k : ℕ, (μ k).toReal * q ^ k) ≤ ∑' k : ℕ, (μ k).toReal :=
        hs.1.tsum_le_tsum (fun k => by
          have hp : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg hp) hmass
      _ = 1 := remark3_tsum_pmf_toReal μ
  have hden_pos : 0 < ∑' k : ℕ, (μ k).toReal * q ^ k := by
    have hterm : (μ 0).toReal ≤ ∑' k : ℕ, (μ k).toReal * q ^ k := by
      have h := hs.1.le_tsum 0 (fun k _ => by positivity)
      simpa using h
    exact (ENNReal.toReal_pos h0 (PMF.apply_ne_top μ 0)).trans_le hterm
  refine ⟨q, ⟨hq0, hq1⟩, ?_⟩
  unfold Probability.BridgeConvergence.tiltMean
  change 1 < (∑' k : ℕ, (k : ℝ) * (μ k).toReal * q ^ k) /
    ∑' k : ℕ, (μ k).toReal * q ^ k
  apply (one_lt_div hden_pos).2
  have hnum_one : 1 < ∑' k : ℕ, (k : ℝ) * (μ k).toReal * q ^ k := hqNr.trans_le hnum_lower
  linarith


/-- The mean-matching theorem for arbitrary weights, specialized to the atoms of a PMF. The
returned normalized law has summable first and second moments because its tilt lies strictly
below one. -/
private lemma remark3_exists_normalized_critical_tilt (μ : PMF ℕ)
    (hsup : 1 < ∑' k : ℕ, (k : ℝ≥0∞) * μ k) (h0 : μ 0 ≠ 0) :
    ∃ (ν : PMF ℕ) (s : ℝ≥0) (c : ℝ≥0∞), 0 < s ∧ s < 1 ∧
      (∀ k, ν k = c * (s : ℝ≥0∞) ^ k * μ k) ∧ c ≠ 0 ∧ c ≠ ∞ ∧
      Probability.BridgeConvergence.stepMean ν = 1 ∧
      Summable (fun k : ℕ => (k : ℝ) * (ν k).toReal) ∧
      Summable (fun k : ℕ => (k : ℝ) ^ 2 * (ν k).toReal) := by
  obtain ⟨q₁, hq₁, hmean₁⟩ := remark3_exists_upper_mean μ hsup h0
  let w : ℕ → ℝ≥0 := Probability.BridgeConvergence.stepWeights μ
  have hw0 : w 0 ≠ 0 := ENNReal.toNNReal_ne_zero.2 ⟨h0, PMF.apply_ne_top μ 0⟩
  have hw : ∃ k, w k ≠ 0 := ⟨0, hw0⟩
  have hsum : ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      Summable (fun k : ℕ => (w k : ℝ) * q ^ k) ∧
        Summable (fun k : ℕ => (k : ℝ) * (w k : ℝ) * q ^ k) := by
    intro q hq
    exact remark3_summable_tilts μ hq
  have hleast : (Probability.BridgeConvergence.leastPositiveDegree w : ℝ) < 1 := by
    have hz : Probability.BridgeConvergence.leastPositiveDegree w = 0 := by
      rw [Probability.BridgeConvergence.leastPositiveDegree, Nat.sInf_eq_zero]
      exact Or.inl hw0
    rw [hz]
    norm_num
  obtain ⟨q, hq0, hq1, hqm⟩ := Probability.BridgeConvergence.exists_tilt_mean w 1 hw hsum
    hq₁ hleast hmean₁
  let s : ℝ≥0 := ⟨q, hq0.le⟩
  have hs0 : 0 < s := hq0
  have hs1 : s < 1 := by exact_mod_cast hq1
  have hsraw := hsum q ⟨hq0, hq1⟩
  have hmass0 : Probability.WeightedBridge.stepTotalMass
      (Probability.WeightedBridge.tilt w 1 s) ≠ 0 := by
    rw [Probability.WeightedBridge.stepTotalMass, ne_eq, ENNReal.tsum_eq_zero]
    push Not
    refine ⟨0, ?_⟩
    simp [Probability.WeightedBridge.tilt, w, Probability.BridgeConvergence.stepWeights,
      h0, PMF.apply_ne_top]
  have hmassTop : Probability.WeightedBridge.stepTotalMass
      (Probability.WeightedBridge.tilt w 1 s) ≠ ∞ := by
    rw [Probability.WeightedBridge.stepTotalMass]
    apply ENNReal.tsum_coe_ne_top_iff_summable.2
    apply NNReal.summable_coe.mp
    apply hsraw.1.congr
    intro k
    simp only [Probability.WeightedBridge.tilt, one_mul, NNReal.coe_mul, NNReal.coe_pow]
    rw [mul_comm]
    rfl
  let ν : PMF ℕ := Probability.BridgeConvergence.normalizedTiltAt w s hmass0 hmassTop
  let M : ℝ≥0∞ := Probability.WeightedBridge.stepTotalMass
    (Probability.WeightedBridge.tilt w 1 s)
  let c : ℝ≥0∞ := M⁻¹
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.2 hmassTop
  have hcTop : c ≠ ∞ := ENNReal.inv_ne_top.2 hmass0
  have htilt (k : ℕ) : ν k = c * (s : ℝ≥0∞) ^ k * μ k := by
    change (Probability.WeightedBridge.tilt w 1 s k : ℝ≥0∞) / M = _
    rw [div_eq_mul_inv]
    change (1 : ℝ≥0∞) * (s : ℝ≥0∞) ^ k * ((μ k).toNNReal : ℝ≥0∞) * M⁻¹ = _
    rw [ENNReal.coe_toNNReal (PMF.apply_ne_top μ k)]
    dsimp [c]
    ring
  have hreal (k : ℕ) : (ν k).toReal = c.toReal * (s : ℝ) ^ k * (μ k).toReal := by
    rw [htilt]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal]
  have hmoment (p : ℕ) : Summable (fun k : ℕ => (k : ℝ) ^ p * (ν k).toReal) := by
    have hraw := remark3_summable_tilt_power μ hq0 hq1 p
    have hc := hraw.mul_left c.toReal
    apply hc.congr
    intro k
    rw [hreal]
    change c.toReal * ((k : ℝ) ^ p * (μ k).toReal * q ^ k) =
      (k : ℝ) ^ p * (c.toReal * q ^ k * (μ k).toReal)
    ring
  have hmean : Probability.BridgeConvergence.stepMean ν = 1 := by
    change Probability.BridgeConvergence.stepMean
      (Probability.BridgeConvergence.normalizedTiltStepLaw w 1 s hmass0 hmassTop) = 1
    rw [Probability.BridgeConvergence.stepMean_normalizedTiltStepLaw w zero_lt_one]
    exact hqm
  have hfirst : Summable (fun k : ℕ => (k : ℝ) * (ν k).toReal) := by
    simpa using hmoment 1
  exact ⟨ν, s, c, hs0, hs1, htilt, hc0, hcTop, hmean, hfirst, hmoment 2⟩


private lemma remark3_isCritical_of_stepMean (ν : PMF ℕ)
    (hfirst : Summable (fun k : ℕ => (k : ℝ) * (ν k).toReal))
    (hmean : Probability.BridgeConvergence.stepMean ν = 1) : IsCritical ν := by
  have hint : Integrable (fun k : ℕ => (k : ℝ)) ν.toMeasure := by
    rw [Probability.BridgeConvergence.integrable_pmf_iff]
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _), mul_comm] using hfirst
  have hreal : ∫ k : ℕ, (k : ℝ) ∂ν.toMeasure = 1 := by
    rw [ν.integral_eq_tsum _ hint]
    change (∑' k : ℕ, (ν k).toReal * (k : ℝ)) = 1
    simpa only [Probability.BridgeConvergence.stepMean, mul_comm] using hmean
  apply (isCritical_iff_offspringMean_eq_one ν).2
  rw [BGW.LocallyFinite.offspringMean]
  have heq : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν.toMeasure) =
      ENNReal.ofReal (∫ k : ℕ, (k : ℝ) ∂ν.toMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun k => by positivity)]
    apply lintegral_congr
    intro k
    simp
  rw [heq, hreal, ENNReal.ofReal_one]

private lemma remark3_memLp_two_of_summable (ν : PMF ℕ)
    (hsecond : Summable (fun k : ℕ => (k : ℝ) ^ 2 * (ν k).toReal)) :
    MemLp (fun j : ℕ => (j : ℝ)) 2 ν.toMeasure := by
  rw [memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable]
  rw [Probability.BridgeConvergence.integrable_pmf_iff]
  simpa only [Real.norm_of_nonneg (sq_nonneg _), mul_comm] using hsecond

private lemma remark3_summable_centered_second (ν : PMF ℕ)
    (hsecond : Summable (fun k : ℕ => (k : ℝ) ^ 2 * (ν k).toReal)) :
    Summable (fun k : ℕ => ((k : ℝ) - 1) ^ 2 * (ν k).toReal) := by
  have hmass : Summable (fun k : ℕ => (ν k).toReal) :=
    ENNReal.summable_toReal (PMF.tsum_coe_ne_top ν)
  have hbound := (hsecond.mul_left 2).add (hmass.mul_left 2)
  apply hbound.of_nonneg_of_le (fun k => by positivity)
  intro k
  have hk : ((k : ℝ) - 1) ^ 2 ≤ 2 * (k : ℝ) ^ 2 + 2 := by
    nlinarith [sq_nonneg ((k : ℝ) + 1)]
  calc
    ((k : ℝ) - 1) ^ 2 * (ν k).toReal ≤ (2 * (k : ℝ) ^ 2 + 2) * (ν k).toReal :=
      mul_le_mul_of_nonneg_right hk ENNReal.toReal_nonneg
    _ = 2 * ((k : ℝ) ^ 2 * (ν k).toReal) + 2 * (ν k).toReal := by ring

private lemma remark3_offspringVariance_eq_ofReal (ν : PMF ℕ)
    (h : Summable (fun k : ℕ => ((k : ℝ) - 1) ^ 2 * (ν k).toReal)) :
    offspringVariance ν = ENNReal.ofReal (∑' k : ℕ, ((k : ℝ) - 1) ^ 2 * (ν k).toReal) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) h]
  unfold offspringVariance
  apply tsum_congr
  intro k
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal (PMF.apply_ne_top ν k)]

private lemma remark3_offspringVariance_lt_top (ν : PMF ℕ)
    (hsecond : Summable (fun k : ℕ => (k : ℝ) ^ 2 * (ν k).toReal)) :
    offspringVariance ν < ∞ := by
  rw [remark3_offspringVariance_eq_ofReal ν (remark3_summable_centered_second ν hsecond)]
  exact ENNReal.ofReal_lt_top

private lemma remark3_offspringVariance_pos (ν : PMF ℕ) {j : ℕ} (hj : 2 ≤ j)
    (hνj : ν j ≠ 0) (hsecond : Summable (fun k : ℕ => (k : ℝ) ^ 2 * (ν k).toReal)) :
    0 < offspringVariance ν := by
  have hcentered := remark3_summable_centered_second ν hsecond
  have hterm : 0 < ((j : ℝ) - 1) ^ 2 * (ν j).toReal := by
    have hsq : 0 < ((j : ℝ) - 1) ^ 2 := by
      apply sq_pos_of_pos
      have : 1 < (j : ℝ) := by exact_mod_cast (show 1 < j by omega)
      linarith
    exact mul_pos hsq (ENNReal.toReal_pos hνj (PMF.apply_ne_top ν j))
  rw [remark3_offspringVariance_eq_ofReal ν hcentered]
  exact ENNReal.ofReal_pos.2 (hcentered.tsum_pos (fun k => by positivity) j hterm)


private lemma remark3_measure_tilt (μ ν : PMF ℕ) (s : ℝ≥0) (c : ℝ≥0∞)
    (htilt : ∀ k, ν k = c * (s : ℝ≥0∞) ^ k * μ k) (k : ℕ) :
    ν.toMeasure {k} = c * (s : ℝ≥0∞) ^ k * μ.toMeasure {k} := by
  simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using htilt k

private lemma remark3_admissible_iff_tilt (μ ν : PMF ℕ) (s : ℝ≥0) (c : ℝ≥0∞)
    (htilt : ∀ k, ν k = c * (s : ℝ≥0∞) ^ k * μ k) (hc : c ≠ 0) (hs : 0 < s) (n : ℕ) :
    Admissible ν n ↔ Admissible μ n := by
  change LocallyFinite.bienaymeLaw ν.toMeasure (LocallyFinite.sizeEvent n) ≠ 0 ↔
    LocallyFinite.bienaymeLaw μ.toMeasure (LocallyFinite.sizeEvent n) ≠ 0
  apply LocallyFinite.bienaymeLaw_sizeEvent_ne_zero_iff_tilt μ.toMeasure ν.toMeasure c
    (s : ℝ≥0∞) (remark3_measure_tilt μ ν s c htilt) hc
  exact_mod_cast hs.ne'

private lemma remark3_exactTreeLaw_eq_tilt (μ ν : PMF ℕ) (s : ℝ≥0) (c : ℝ≥0∞)
    (htilt : ∀ k, ν k = c * (s : ℝ≥0∞) ^ k * μ k) (hc : c ≠ 0) (hcTop : c ≠ ∞)
    (hs : 0 < s) (n : ℕ) :
    DiscreteForest.exactTreeLaw ν n = DiscreteForest.exactTreeLaw μ n := by
  have hadm := remark3_admissible_iff_tilt μ ν s c htilt hc hs n
  have hcond : (LocallyFinite.bienaymeLaw ν.toMeasure)[|LocallyFinite.sizeEvent n] =
      (LocallyFinite.bienaymeLaw μ.toMeasure)[|LocallyFinite.sizeEvent n] := by
    apply LocallyFinite.cond_sizeEvent_eq_of_tilt μ.toMeasure ν.toMeasure c (s : ℝ≥0∞)
      (remark3_measure_tilt μ ν s c htilt) hc hcTop
    · exact_mod_cast hs.ne'
    · exact ENNReal.coe_ne_top
  by_cases h : Admissible μ n
  · have hν : Admissible ν n := hadm.2 h
    have heqν : DiscreteForest.exactTreeLaw ν n =
        (⟨(LocallyFinite.bienaymeLaw ν.toMeasure)[|LocallyFinite.sizeEvent n],
          LocallyFinite.isProbabilityMeasure_cond_sizeEvent ν.toMeasure hν⟩ :
            ProbabilityMeasure LocallyFinite.Tree) := dite_eq_left hν
    have heqμ : DiscreteForest.exactTreeLaw μ n =
        (⟨(LocallyFinite.bienaymeLaw μ.toMeasure)[|LocallyFinite.sizeEvent n],
          LocallyFinite.isProbabilityMeasure_cond_sizeEvent μ.toMeasure h⟩ :
            ProbabilityMeasure LocallyFinite.Tree) := dite_eq_left h
    rw [heqν, heqμ]
    exact Subtype.ext hcond
  · have hν : ¬Admissible ν n := fun h' => h (hadm.1 h')
    have heqν : DiscreteForest.exactTreeLaw ν n =
        (⟨Measure.dirac LocallyFinite.leaf, inferInstance⟩ :
          ProbabilityMeasure LocallyFinite.Tree) := dite_eq_right hν
    have heqμ : DiscreteForest.exactTreeLaw μ n =
        (⟨Measure.dirac LocallyFinite.leaf, inferInstance⟩ :
          ProbabilityMeasure LocallyFinite.Tree) := dite_eq_right h
    rw [heqν, heqμ]

private lemma remark3_apply_ne_zero_iff_tilt (μ ν : PMF ℕ) (s : ℝ≥0) (c : ℝ≥0∞)
    (htilt : ∀ k, ν k = c * (s : ℝ≥0∞) ^ k * μ k) (hc : c ≠ 0) (hs : 0 < s) (k : ℕ) :
    ν k ≠ 0 ↔ μ k ≠ 0 := by
  have hsE : (s : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.ne'
  simp [htilt k, hc, hsE]

/-- A supercritical aperiodic law charging zero has a critical exponential tilt satisfying the
standing assumptions at index two, with the same size-conditioned tree laws. -/
theorem remark3_tilt {μ : PMF ℕ} (hsup : 1 < ∑' k : ℕ, (k : ℝ≥0∞) * μ k) (h0 : μ 0 ≠ 0)
    (hap : AddSubgroup.closure (((↑) : ℕ → ℤ) '' {j : ℕ | μ j ≠ 0}) = ⊤) :
    ∃ μ' : PMF ℕ, (∃ s : ℝ≥0, 0 < s ∧ s < 1 ∧ ∃ c : ℝ≥0∞, ∀ k, μ' k = c * (s : ℝ≥0∞) ^ k * μ k) ∧
      MainAssumptions μ' 2 ∧
      (∀ n, DiscreteForest.exactTreeLaw μ' n = DiscreteForest.exactTreeLaw μ n) ∧
      ∃ B : ℕ → ℝ, IsNorming μ' 2 B := by
  obtain ⟨ν, s, c, hs0, hs1, htilt, hc0, hcTop, hmean, hfirst, hsecond⟩ :=
    remark3_exists_normalized_critical_tilt μ hsup h0
  have hc : IsCritical ν := remark3_isCritical_of_stepMean ν hfirst hmean
  have hν0 : ν 0 ≠ 0 := (remark3_apply_ne_zero_iff_tilt μ ν s c htilt hc0 hs0 0).2 h0
  have hne : ν 1 ≠ 1 := by
    intro h1
    have hsupp := (ν.apply_eq_one_iff 1).1 h1
    have hmem : 0 ∈ ν.support := hν0
    rw [hsupp] at hmem
    simp at hmem
  obtain ⟨j, hj, hνj⟩ := hc.exists_two_le_ne_zero hne
  have hmemlp : MemLp (fun k : ℕ => (k : ℝ)) 2 ν.toMeasure :=
    remark3_memLp_two_of_summable ν hsecond
  have hvarpos : 0 < offspringVariance ν := remark3_offspringVariance_pos ν hj hνj hsecond
  have hvarfin : offspringVariance ν < ∞ := remark3_offspringVariance_lt_top ν hsecond
  have hapν : AddSubgroup.closure (((↑) : ℕ → ℤ) '' {j : ℕ | ν j ≠ 0}) = ⊤ := by
    have hset : {j : ℕ | ν j ≠ 0} = {j : ℕ | μ j ≠ 0} := by
      ext k
      exact remark3_apply_ne_zero_iff_tilt μ ν s c htilt hc0 hs0 k
    rw [hset]
    exact hap
  have hmain : MainAssumptions ν 2 :=
    ⟨by norm_num, hc, Or.inl ⟨rfl, hvarpos, hvarfin⟩, hapν⟩
  refine ⟨ν, ⟨s, hs0, hs1, c, htilt⟩, hmain,
    remark3_exactTreeLaw_eq_tilt μ ν s c htilt hc0 hcTop hs0, ?_⟩
  exact ⟨_, (Scalar.stableDomain_of_finiteVariance hc hne hmemlp).isRealStableAttracted⟩


/-- The conclusion of Remark 3 follows once Theorem 3 is available for critical laws satisfying
the standing assumptions. -/
theorem remark3_of_theorem3
    (hT3 : ∀ (ν : PMF ℕ) (B : ℕ → ℝ), MainAssumptions ν 2 → IsNorming ν 2 B →
      (∀ᶠ n in atTop, Admissible ν n) ∧ Tendsto (fun n => exactHeightContourLaw ν B n) atTop
        (𝓝 ((excLaw 2).map fun p => (p.2, p.2))))
    {μ : PMF ℕ} (hsup : 1 < ∑' k : ℕ, (k : ℝ≥0∞) * μ k) (h0 : μ 0 ≠ 0)
    (hap : AddSubgroup.closure (((↑) : ℕ → ℤ) '' {j : ℕ | μ j ≠ 0}) = ⊤) :
    ∃ μ' : PMF ℕ, (∃ s : ℝ≥0, 0 < s ∧ s < 1 ∧ ∃ c : ℝ≥0∞, ∀ k, μ' k = c * (s : ℝ≥0∞) ^ k * μ k) ∧
      MainAssumptions μ' 2 ∧
      (∀ n, DiscreteForest.exactTreeLaw μ' n = DiscreteForest.exactTreeLaw μ n) ∧
      ∃ B : ℕ → ℝ, IsNorming μ' 2 B ∧ (∀ᶠ n in atTop, Admissible μ n) ∧
        Tendsto (fun n => exactHeightContourLaw μ B n) atTop
          (𝓝 ((excLaw 2).map fun p => (p.2, p.2))) := by
  obtain ⟨ν, ⟨s, hs0, hs1, c, htilt⟩, hmain, htrees, B, hB⟩ := remark3_tilt hsup h0 hap
  have hc0 : c ≠ 0 := by
    intro hc
    have hone := ν.tsum_coe
    have hall : ∀ k, ν k = 0 := by
      intro k
      simp [htilt k, hc]
    simp [hall] at hone
  have hadm (n : ℕ) : Admissible ν n ↔ Admissible μ n :=
    remark3_admissible_iff_tilt μ ν s c htilt hc0 hs0 n
  obtain ⟨hνadm, hlim⟩ := hT3 ν B hmain hB
  refine ⟨ν, ⟨s, hs0, hs1, c, htilt⟩, hmain, htrees, B, hB, ?_, ?_⟩
  · exact hνadm.mono fun n hn => (hadm n).1 hn
  · have heq : (fun n => exactHeightContourLaw μ B n) =
        (fun n => exactHeightContourLaw ν B n) := by
      funext n
      unfold exactHeightContourLaw
      rw [htrees n]
    rw [heq]
    exact hlim

end DuquesneTheorem
