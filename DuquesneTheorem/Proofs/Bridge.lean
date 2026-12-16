/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import DuquesneTheorem.Defs

/-!
# From the paper's assumptions to the library's hypotheses
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.StableTrees
open scoped NNReal ENNReal

namespace DuquesneTheorem

private lemma eq_pure_one_of_apply_one {μ : PMF ℕ} (hμ : μ 1 = 1) : μ = PMF.pure 1 := by
  have hs : μ.support = {1} := (μ.apply_eq_one_iff 1).1 hμ
  ext k
  by_cases hk : k = 1
  · subst k
    simpa using hμ
  · have hk0 : μ k = 0 := (μ.apply_eq_zero_iff k).2 (by
      intro hmem
      have : k ∈ ({1} : Set ℕ) := hs ▸ hmem
      exact hk (by simpa using this))
    simp [hk0, PMF.pure_apply, hk]

private lemma memLp_offspring_of_offspringVariance {μ : PMF ℕ}
    (hvar : offspringVariance μ < ∞) : MemLp (fun j : ℕ => (j : ℝ)) 2 μ.toMeasure := by
  have hc : MemLp (fun j : ℕ => (j : ℝ) - 1) 2 μ.toMeasure := by
    rw [memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable]
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (μ := μ.toMeasure)
      (f := fun j : ℕ => ((j : ℝ) - 1) ^ 2)
      (Eventually.of_forall fun j => sq_nonneg ((j : ℝ) - 1)), lintegral_countable']
    simpa only [offspringVariance, PMF.toMeasure_apply_singleton μ _
      (measurableSet_singleton _)] using hvar
  convert hc.add (memLp_const (1 : ℝ)) using 1
  funext j
  simp only [Pi.add_apply]
  ring

/-- The paper's criticality assumption is the library's `IsCritical`. -/
theorem MainAssumptions.isCritical {μ : PMF ℕ} {θ : ℝ} (h : MainAssumptions μ θ) :
    IsCritical μ :=
  h.critical

/-- A law satisfying the paper's standing assumptions is not concentrated at one. -/
theorem MainAssumptions.one_ne {μ : PMF ℕ} {θ : ℝ} (h : MainAssumptions μ θ) : μ 1 ≠ 1 := by
  intro hμ
  have hμpure : μ = PMF.pure 1 := eq_pure_one_of_apply_one hμ
  rcases h.domain with ⟨-, hvpos, -⟩ | ⟨L, hL, htail⟩
  · have hv : offspringVariance μ = 0 := by
      rw [offspringVariance, ENNReal.tsum_eq_zero]
      intro k
      rw [hμpure]
      by_cases hk : k = 1
      · subst k
        simp
      · rw [PMF.pure_apply_of_ne _ _ hk, mul_zero]
    rw [hv] at hvpos
    exact (lt_irrefl 0 hvpos)
  · have hpos : ∀ᶠ j : ℕ in atTop, 0 < L (j : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually hL.2.2.1
    obtain ⟨N, hN⟩ := eventually_atTop.1 hpos
    let j := max 2 N
    have hj : 2 ≤ j := le_max_left _ _
    have hLj : 0 < L (j : ℝ) := hN j (le_max_right _ _)
    have hmeasure : μ.toMeasure (Set.Ici j) = 0 := by
      rw [hμpure, PMF.toMeasure_pure_apply _ _ measurableSet_Ici]
      simp only [Set.mem_Ici]
      simp [show ¬j ≤ 1 by omega]
    have hprod : (j : ℝ) ^ (-θ) * L j = 0 := by
      rw [← htail j (by omega), hmeasure]
      rfl
    rcases mul_eq_zero.1 hprod with hp | hl
    · exact (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < j by omega)) _).ne' hp
    · exact hLj.ne' hl

/-- A critical nondegenerate law has positive probability of zero offspring. -/
theorem MainAssumptions.zero_ne {μ : PMF ℕ} {θ : ℝ} (h : MainAssumptions μ θ) : μ 0 ≠ 0 :=
  h.isCritical.apply_zero_ne_zero h.one_ne

/- The structure projection `MainAssumptions.aperiodic` is already the requested bridge:
`StableTrees.Attraction.Aperiodic μ` is definitionally the type of this field. -/

/-- The paper's domain-of-attraction assumption supplies a library stable-domain norming. -/
theorem MainAssumptions.exists_stableDomain {μ : PMF ℕ} {θ : ℝ} (h : MainAssumptions μ θ) :
    ∃ a, StableTrees.StableDomain μ θ a := by
  rcases h.domain with ⟨rfl, -, hvfin⟩ | ⟨L, hL, htail⟩
  · exact ⟨_, Scalar.stableDomain_of_finiteVariance h.isCritical h.one_ne
      (memLp_offspring_of_offspringVariance hvfin)⟩
  · exact Attraction.exists_stableDomain_of_tail h.isCritical h.one_ne h.theta_mem hL.1
      (fun x hx => hL.2.1 x hx.le) hL.2.2.2 htail

/-- Every law satisfying the paper's assumptions has a real stable norming sequence. -/
theorem MainAssumptions.exists_isNorming {μ : PMF ℕ} {θ : ℝ} (h : MainAssumptions μ θ) :
    ∃ B, IsNorming μ θ B := by
  obtain ⟨a, ha⟩ := h.exists_stableDomain
  exact ⟨a, ha.isRealStableAttracted⟩

private lemma isStableAttracted_of_isNorming {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hB : IsNorming μ θ B) : Attraction.IsStableAttracted (stepLaw μ) θ 0 B := by
  refine ⟨hB.index_mem, ?_, (stableLaw θ : Measure ℝ), inferInstance, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp hB.pos
    exact ⟨N, hN⟩
  · intro lam hlam
    exact integral_exp_neg_mul_stableLaw hB.index_mem hlam.le
  · intro f
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hB.converges) f
    refine h.congr' ?_
    filter_upwards [] with n
    have hmap : (BGW.Probability.RealWalk.scaledSumLaw (realOffspringStepLaw μ) B n : Measure ℝ) =
        (BGW.Probability.RandomWalk.intWalk (stepLaw μ) n).map
          (fun z : ℤ => (z : ℝ) / B n) := by
      change Measure.map (fun x : ℝ => x / B n)
        (BGW.Probability.RealWalk.sumLaw (castLaw (stepLaw μ)) n : Measure ℝ) = _
      rw [sumLaw_castLaw, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [hmap]
    simp

/-- Convergence of types: any real stable norming is asymptotic to any stable-domain norming. -/
theorem IsNorming.tendsto_norming_ratio {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (hB : IsNorming μ θ B)
    {a : ℕ → ℝ} (ha : StableDomain μ θ a) :
    Tendsto (fun n => B n / a n) atTop (𝓝 1) := by
  exact Attraction.TransformConvergence.norming_ratio_tendsto_one (stepLaw μ)
    (isStableAttracted_of_isNorming hB) (Attraction.stableDomain_isStableAttracted ha)

end DuquesneTheorem
