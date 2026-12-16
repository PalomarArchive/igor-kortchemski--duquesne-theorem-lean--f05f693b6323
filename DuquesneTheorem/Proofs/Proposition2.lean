/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import DuquesneTheorem.Defs

/-!
# Helpers for `proposition2`

The canonical integer walk is compared with the library's real walk. On the support of the jump
law, first hitting `-j` and first weakly crossing `-j` coincide. The desired formula is then the
library's first-passage form of Kemperman's identity.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory BGW BGW.StableTrees
open scoped NNReal ENNReal BigOperators

namespace DuquesneTheorem

private def proposition2IntToReal (ω : ℕ → ℤ) : ℕ → ℝ := fun i => (ω i : ℝ)

private lemma proposition2_measurable_intToReal : Measurable proposition2IntToReal := by
  unfold proposition2IntToReal
  fun_prop

private lemma proposition2_measurable_walk (k : ℕ) : Measurable (fun ω : ℕ → ℤ => walk ω k) := by
  unfold walk
  fun_prop

private lemma proposition2_map_intToReal (μ : PMF ℕ) :
    (jumpSeqLaw μ).map proposition2IntToReal =
      (Probability.RealWalk.iidLaw (realOffspringStepLaw μ) : Measure (ℕ → ℝ)) := by
  change (Measure.infinitePi fun _ : ℕ => stepLaw μ).map
      (fun ω i => ((ω i : ℤ) : ℝ)) =
    Measure.infinitePi fun _ : ℕ => (stepLaw μ).map (fun z : ℤ => (z : ℝ))
  exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => stepLaw μ) (fun _ => by fun_prop)

private lemma proposition2_map_prefix (μ : PMF ℕ) (n : ℕ) :
    (jumpSeqLaw μ).map (fun (ω : ℕ → ℤ) (i : Fin n) => ω i) =
      Measure.pi (fun _ : Fin n => stepLaw μ) :=
  (Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective).trans
    (Measure.infinitePi_eq_pi _)

private lemma proposition2_walk_measureReal (μ : PMF ℕ) (n : ℕ) (z : ℤ) :
    (jumpSeqLaw μ).real {ω | walk ω n = z} = walkProb μ n z := by
  have hmap : (jumpSeqLaw μ).map (fun ω => walk ω n) = walkLaw μ n := by
    rw [← Attraction.intWalk_stepLaw]
    rw [← Probability.RandomWalk.map_sum_pi_eq_intWalk, ← proposition2_map_prefix]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext ω
    exact (Fin.sum_univ_eq_sum_range (fun i => ω i) n).symm
  have hprob : walkProb μ (n : ℤ) z = (walkLaw μ n).real {z} := by
    simp [walkProb]
  rw [hprob, ← hmap, map_measureReal_apply (proposition2_measurable_walk n) (measurableSet_singleton _)]
  rfl

private lemma proposition2_hittingTime_eq_nat_iff (j : ℤ) (ω : ℕ → ℤ) (n : ℕ) :
    hittingTime j ω = (n : ℕ∞) ↔
      walk ω n = -j ∧ ∀ k < n, walk ω k ≠ -j := by
  rw [hittingTime, iInf_subtype']
  constructor
  · intro h
    obtain ⟨⟨⟨k, hk⟩, hkeq⟩, hlower⟩ := ENat.iInf_eq_natCast_iff.mp h
    have hkn : k = n := by exact_mod_cast hkeq
    subst k
    refine ⟨hk, fun q hq => ?_⟩
    intro hqval
    have hqn := hlower ⟨q, hqval⟩
    exact (not_le_of_gt (by exact_mod_cast hq)) hqn
  · rintro ⟨hn, hbefore⟩
    apply ENat.iInf_eq_natCast_iff.mpr
    refine ⟨⟨⟨n, hn⟩, rfl⟩, ?_⟩
    rintro ⟨k, hk⟩
    by_contra hkn
    have hlt : k < n := by exact_mod_cast (lt_of_not_ge hkn)
    exact hbefore k hlt hk

private lemma proposition2_walkHitTime_eq_nat_iff (j n : ℕ) (w : ℕ → ℝ) :
    walkHitTime j w = (n : ℕ∞) ↔
      Probability.RealWalk.partialSum w n ≤ -(j : ℝ) ∧
        ∀ k < n, -(j : ℝ) < Probability.RealWalk.partialSum w k := by
  rw [walkHitTime, ← iInf_subtype'']
  constructor
  · intro h
    obtain ⟨⟨⟨k, hk⟩, hkeq⟩, hlower⟩ := ENat.iInf_eq_natCast_iff.mp h
    have hkn : k = n := by exact_mod_cast hkeq
    subst k
    refine ⟨hk, fun q hq => ?_⟩
    by_contra hqn
    have hqmem : q ∈ {q : ℕ | Probability.RealWalk.partialSum w q ≤ -(j : ℝ)} :=
      le_of_not_gt hqn
    have hle := hlower ⟨q, hqmem⟩
    exact (not_le_of_gt (by exact_mod_cast hq)) hle
  · rintro ⟨hn, hbefore⟩
    apply ENat.iInf_eq_natCast_iff.mpr
    refine ⟨⟨⟨n, hn⟩, rfl⟩, ?_⟩
    rintro ⟨k, hk⟩
    by_contra hkn
    have hlt : k < n := by exact_mod_cast (lt_of_not_ge hkn)
    exact (not_lt_of_ge hk) (hbefore k hlt)

private lemma proposition2_walk_succ (ω : ℕ → ℤ) (k : ℕ) :
    walk ω (k + 1) = walk ω k + ω k := by
  simp [walk, Finset.sum_range_succ]

private lemma proposition2_exists_eq_of_walk_le {j : ℕ} (hj : 1 ≤ j) (ω : ℕ → ℤ)
    (hsteps : ∀ i, -1 ≤ ω i) {q : ℕ} (hq : walk ω q ≤ -(j : ℤ)) :
    ∃ k ≤ q, walk ω k = -(j : ℤ) := by
  induction q with
  | zero =>
      simp only [walk, Finset.range_zero, Finset.sum_empty] at hq
      omega
  | succ q ih =>
      by_cases heq : walk ω (q + 1) = -(j : ℤ)
      · exact ⟨q + 1, le_rfl, heq⟩
      · have hprev : walk ω q ≤ -(j : ℤ) := by
          have hnext := proposition2_walk_succ ω q
          have hstep := hsteps q
          omega
        obtain ⟨k, hkq, hk⟩ := ih hprev
        exact ⟨k, hkq.trans (Nat.le_succ q), hk⟩

private lemma proposition2_partialSum_intToReal (ω : ℕ → ℤ) (k : ℕ) :
    Probability.RealWalk.partialSum (proposition2IntToReal ω) k = (walk ω k : ℝ) := by
  simp [Probability.RealWalk.partialSum, proposition2IntToReal, walk]

private lemma proposition2_walkHitTime_intToReal {j : ℕ} (hj : 1 ≤ j) (ω : ℕ → ℤ)
    (hsteps : ∀ i, -1 ≤ ω i) (n : ℕ) :
    walkHitTime j (proposition2IntToReal ω) = (n : ℕ∞) ↔ hittingTime j ω = (n : ℕ∞) := by
  rw [proposition2_walkHitTime_eq_nat_iff, proposition2_hittingTime_eq_nat_iff]
  constructor
  · rintro ⟨hn, hbefore⟩
    rw [proposition2_partialSum_intToReal] at hn
    have hn' : walk ω n ≤ -(j : ℤ) := by exact_mod_cast hn
    obtain ⟨k, hkn, hk⟩ := proposition2_exists_eq_of_walk_le hj ω hsteps hn'
    have hkeq : k = n := by
      by_contra hne
      have hlt : k < n := Nat.lt_of_le_of_ne hkn hne
      have hreal := hbefore k hlt
      rw [proposition2_partialSum_intToReal, hk] at hreal
      norm_cast at hreal
      exact lt_irrefl _ hreal
    subst k
    refine ⟨hk, fun q hqn hq => ?_⟩
    have hreal := hbefore q hqn
    rw [proposition2_partialSum_intToReal, hq] at hreal
    norm_cast at hreal
    exact lt_irrefl _ hreal
  · rintro ⟨hn, hbefore⟩
    have hnreal : Probability.RealWalk.partialSum (proposition2IntToReal ω) n ≤ -(j : ℝ) := by
      rw [proposition2_partialSum_intToReal, hn]
      norm_cast
    refine ⟨hnreal, fun k hkn => ?_⟩
    rw [proposition2_partialSum_intToReal]
    by_contra hk
    have hk' : walk ω k ≤ -(j : ℤ) := by exact_mod_cast le_of_not_gt hk
    obtain ⟨q, hqk, hq⟩ := proposition2_exists_eq_of_walk_le hj ω hsteps hk'
    exact hbefore q (hqk.trans_lt hkn) hq

private lemma proposition2_ae_steps (μ : PMF ℕ) :
    ∀ᵐ ω ∂(jumpSeqLaw μ), ∀ i, -1 ≤ ω i := by
  let offspringSteps : (ℕ → ℕ) → (ℕ → ℤ) := fun K i => (K i : ℤ) - 1
  have hmeas : Measurable offspringSteps := by
    unfold offspringSteps
    fun_prop
  have hmap : (Measure.infinitePi fun _ : ℕ => μ.toMeasure).map offspringSteps = jumpSeqLaw μ := by
    unfold offspringSteps jumpSeqLaw stepLaw
    exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => μ.toMeasure)
      (fun _ : ℕ => measurable_of_countable (fun k : ℕ => (k : ℤ) - 1))
  have hgood : MeasurableSet {ω : ℕ → ℤ | ∀ i, -1 ≤ ω i} := by
    rw [show {ω : ℕ → ℤ | ∀ i, -1 ≤ ω i} = ⋂ i, {ω : ℕ → ℤ | -1 ≤ ω i} by ext; simp]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  rw [← hmap, ae_map_iff hmeas.aemeasurable hgood]
  exact Filter.Eventually.of_forall fun K i => by dsimp [offspringSteps]; omega

private lemma proposition2_hitting_measureReal (μ : PMF ℕ) {j n : ℕ} (hj : 1 ≤ j) :
    (jumpSeqLaw μ).real {ω | hittingTime j ω = (n : ℕ∞)} =
      (forestWeight μ j n).toReal := by
  have hreal : (Probability.RealWalk.iidLaw (realOffspringStepLaw μ) : Measure (ℕ → ℝ)).real
      {w | walkHitTime j w = (n : ℕ∞)} = (forestWeight μ j n).toReal := by
    rw [measureReal_def, walkHitTime_mass_eq_forestWeight μ hj n]
  rw [← proposition2_map_intToReal μ] at hreal
  have hset : MeasurableSet {w : ℕ → ℝ | walkHitTime j w = (n : ℕ∞)} :=
    (measurable_walkHitTime j) (measurableSet_singleton _)
  rw [← hreal, map_measureReal_apply proposition2_measurable_intToReal hset]
  apply measureReal_congr
  filter_upwards [proposition2_ae_steps μ] with ω hω
  exact propext (proposition2_walkHitTime_intToReal hj ω hω n).symm

/-- Kemperman's formula for the canonical integer jump sequence. -/
theorem proposition2_aux (μ : PMF ℕ) {j n : ℕ} (hj : 1 ≤ j) (hn : 1 ≤ n) :
    phi μ n j = j / n * (jumpSeqLaw μ).real {ω | walk ω n = -(j : ℤ)} := by
  rw [phi, proposition2_hitting_measureReal μ hj,
    Scalar.forestWeight_toReal_eq μ hj hn, proposition2_walk_measureReal]

end DuquesneTheorem
