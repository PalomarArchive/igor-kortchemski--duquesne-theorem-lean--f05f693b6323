/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import DuquesneTheorem.Proofs.Bridge
public import BGW.StableTrees.LeafConditioning.StableAnalysis.SizeTail

/-!
# Helpers for `lemma1`

The library's asymptotics use a monotone stable-domain norming.  Convergence of types transfers
them to an arbitrary real stable norming.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.StableTrees ProbabilityTheory
open scoped NNReal ENNReal

namespace DuquesneTheorem

variable {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}

/-- Total-progeny point probabilities for an arbitrary stable norming. -/
theorem lemma1_sizeProb_isEquivalent (hμ : MainAssumptions μ θ) (hB : IsNorming μ θ B) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (LocallyFinite.bienaymeLaw μ.toMeasure).real (LocallyFinite.sizeEvent n))
      (fun n : ℕ => Scalar.stableDensity θ 0 / (n * B n)) := by
  obtain ⟨a, ha⟩ := hμ.exists_stableDomain
  have hp : 0 < Scalar.stableDensity θ 0 := stableDensity_pos hμ.theta_mem 0
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hprob := Attraction.sizeProb_asymp ha hμ.aperiodic
  have hfactor := (hprob.div_const (Scalar.stableDensity θ 0)).mul
    (hB.tendsto_norming_ratio ha)
  rw [div_self hp.ne', one_mul] at hfactor
  apply hfactor.congr'
  filter_upwards [eventually_ge_atTop 1, hB.pos] with n hn hBn
  have han : a n ≠ 0 := (ha.pos n hn).ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  dsimp only [Pi.div_apply]
  field_simp

/-- Total-progeny tail probabilities for an arbitrary stable norming. -/
theorem lemma1_sizeTail_isEquivalent (hμ : MainAssumptions μ θ) (hB : IsNorming μ θ B) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (LocallyFinite.bienaymeLaw μ.toMeasure).real (Attraction.sizeGeEvent n))
      (fun n : ℕ => θ * Scalar.stableDensity θ 0 / B n) := by
  obtain ⟨a, ha⟩ := hμ.exists_stableDomain
  have hp : 0 < Scalar.stableDensity θ 0 := stableDensity_pos hμ.theta_mem 0
  have hθ : θ ≠ 0 := by linarith [hμ.theta_mem.1]
  apply Asymptotics.isEquivalent_of_tendsto_one
  have htail := BGW.StableTrees.LeafConditioning.StableAnalysis.SizeTail.sizeTail_asymp ha hμ.aperiodic
  have hfactor := (htail.div_const (θ * Scalar.stableDensity θ 0)).mul
    (hB.tendsto_norming_ratio ha)
  rw [div_self (mul_ne_zero hθ hp.ne'), one_mul] at hfactor
  apply hfactor.congr'
  filter_upwards [eventually_ge_atTop 1, hB.pos] with n hn hBn
  have han : a n ≠ 0 := (ha.pos n hn).ne'
  dsimp only [Pi.div_apply]
  field_simp

/-- Lemma 1, with both asymptotics transferred to the given norming. -/
theorem lemma1_asymptotics (hμ : MainAssumptions μ θ) (hB : IsNorming μ θ B) :
    Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (LocallyFinite.bienaymeLaw μ.toMeasure).real (LocallyFinite.sizeEvent n))
        (fun n : ℕ => Scalar.stableDensity θ 0 / (n * B n)) ∧
      Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (LocallyFinite.bienaymeLaw μ.toMeasure).real (Attraction.sizeGeEvent n))
        (fun n : ℕ => θ * Scalar.stableDensity θ 0 / B n) :=
  ⟨lemma1_sizeProb_isEquivalent hμ hB, lemma1_sizeTail_isEquivalent hμ hB⟩

end DuquesneTheorem
