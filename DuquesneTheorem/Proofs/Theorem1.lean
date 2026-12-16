/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import DuquesneTheorem.Defs
public import BGW.StableTrees.LeafConditioning.Coding.Norming
public import BGW.StableTrees.Scalar.AbstractLocalLimit

/-!
# Helpers for `theorem1`

The local limit theorem is assembled from BGW's canonical attraction, abstract local limit
and regular variation results.  This module contains the paper-facing adapters.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.StableTrees ProbabilityTheory
open scoped NNReal ENNReal

namespace DuquesneTheorem.Theorem1

open BGW.Probability.RandomWalk

private theorem nondegenerate_of_nonlattice_support {μ : PMF ℕ}
    (hnl : ¬ IsLatticeSet (stepSupport μ)) : μ 1 ≠ 1 := by
  intro hμ
  apply hnl
  refine ⟨0, 2, by norm_num, ?_⟩
  rintro z ⟨j, hj, rfl⟩
  have hjmem : j ∈ μ.support :=
    (μ.apply_pos_iff j).mp (pos_iff_ne_zero.mpr hj)
  have hsupp : μ.support = {1} := (μ.apply_eq_one_iff 1).mp hμ
  rw [hsupp] at hjmem
  have hj1 : j = 1 := Set.mem_singleton_iff.mp hjmem
  subst j
  simp

private theorem nonLatticeLaw_of_nonlattice_support {μ : PMF ℕ}
    (hnl : ¬ IsLatticeSet (stepSupport μ)) : ¬ IsLatticeLaw (stepLaw μ) := by
  rintro ⟨b, d, hd, hae⟩
  rw [stepLaw, ae_map_iff (measurable_of_countable _).aemeasurable
    (MeasurableSet.of_discrete)] at hae
  rw [ae_iff_of_countable] at hae
  apply hnl
  refine ⟨b, d, hd, ?_⟩
  rintro z ⟨j, hj, rfl⟩
  exact hae j (by
    simpa [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using hj)

private theorem isStableAttracted_mean {μ : PMF ℕ} {θ : ℝ} {a : ℕ → ℝ}
    (hc : IsCritical μ) (ha : IsNorming μ θ a) :
    Attraction.IsStableAttracted (stepLaw μ) θ (mean (stepLaw μ)) a := by
  rw [Attraction.mean_stepLaw hc]
  exact LeafConditioning.Coding.Norming.isStableAttracted_of_isRealStableAttracted ha

private noncomputable def slowFactor (a : ℕ → ℝ) (θ : ℝ) : ℝ → ℝ := fun x =>
  if 1 ≤ x then a ⌊x⌋₊ / x ^ (1 / θ) else a 1

private theorem isSlowlyVarying_slowFactor {μ : PMF ℕ} {θ : ℝ} {a : ℕ → ℝ}
    (hmono : Monotone a) (hpos : ∀ n, 1 ≤ n → 0 < a n) (ha : IsNorming μ θ a) :
    IsSlowlyVarying (slowFactor a θ) := by
  have hatt := LeafConditioning.Coding.Norming.isStableAttracted_of_isRealStableAttracted ha
  have hrv := Attraction.TransformConvergence.regularlyVaryingSeq (stepLaw μ) hatt
  have hslow := hrv.slowlyVarying_floor_div_rpow hmono hpos
  have hbase : Measurable (fun x : ℝ => a ⌊x⌋₊ / x ^ (1 / θ)) :=
    Analysis.RegularVariation.measurable_floor_ratio a (1 / θ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hbase.ite measurableSet_Ici measurable_const
  · intro x hx
    by_cases hx1 : 1 ≤ x
    · have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1)
      simp only [slowFactor, hx1, ↓reduceIte]
      exact div_nonneg (hpos _ hn).le (Real.rpow_nonneg hx _)
    · simp only [slowFactor, hx1, ↓reduceIte]
      exact (hpos 1 le_rfl).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    simp only [slowFactor, hx, ↓reduceIte]
    exact div_pos (hpos _ hn) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _)
  · intro t ht
    apply (hslow t ht).congr'
    filter_upwards [eventually_ge_atTop (max (1 : ℝ) t⁻¹)] with x hx
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
    have htx1 : 1 ≤ t * x := by
      have hinv : t⁻¹ ≤ x := (le_max_right _ _).trans hx
      have := mul_le_mul_of_nonneg_left hinv ht.le
      simpa [mul_assoc, ht.ne'] using this
    simp [slowFactor, hx1, htx1]

private theorem slowFactor_spec {θ : ℝ} {a : ℕ → ℝ} (n : ℕ) (hn : 1 ≤ n) :
    a n = (n : ℝ) ^ (1 / θ) * slowFactor a θ n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ (1 / θ) ≠ 0 :=
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hnR) _).ne'
  simp only [slowFactor, hnR, ↓reduceIte, Nat.floor_natCast]
  field_simp

/-- The three parts of Theorem 1, used in the proof of `theorem1`. -/
theorem theorem1_main {μ : PMF ℕ} {θ : ℝ}
    (hθ : 1 < θ ∧ θ ≤ 2) (hc : ∑' k : ℕ, (k : ℝ≥0∞) * μ k = 1)
    (hDA : ∃ b : ℕ → ℝ, IsNorming μ θ b) (hnl : ¬ IsLatticeSet (stepSupport μ)) :
    (∃ a : ℕ → ℝ, Monotone a ∧ (∀ n, 1 ≤ n → 0 < a n) ∧ IsNorming μ θ a) ∧
    (∀ a : ℕ → ℝ, Monotone a → (∀ n, 1 ≤ n → 0 < a n) → IsNorming μ θ a →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k : ℤ,
        |a n * walkProb μ n k - Scalar.stableDensity θ (k / a n)| ≤ ε) ∧
    (∀ a : ℕ → ℝ, Monotone a → (∀ n, 1 ≤ n → 0 < a n) → IsNorming μ θ a →
      ∃ l : ℝ → ℝ, IsSlowlyVarying l ∧ ∀ n : ℕ, 1 ≤ n →
        a n = (n : ℝ) ^ (1 / θ) * l n) := by
  have hcrit : IsCritical μ := hc
  have hmean := Attraction.mean_stepLaw hcrit
  have hne := nondegenerate_of_nonlattice_support hnl
  have hlaw := nonLatticeLaw_of_nonlattice_support hnl
  obtain ⟨b, hb⟩ := hDA
  obtain ⟨⟨a₀, ha₀⟩, -⟩ :=
    LeafConditioning.Coding.Norming.stableDomain_of_isRealStableAttracted hcrit hne hb
  refine ⟨⟨a₀, ha₀.monotone, ha₀.pos, ha₀.isRealStableAttracted⟩, ?_, ?_⟩
  · intro a hmono hpos ha ε hε
    have hatt0 := LeafConditioning.Coding.Norming.isStableAttracted_of_isRealStableAttracted ha
    have hatt : Attraction.IsStableAttracted (stepLaw μ) θ (mean (stepLaw μ)) a := by
      rw [hmean]
      exact ⟨hθ, hatt0.pos, hatt0.converges⟩
    obtain ⟨N, hN⟩ := Scalar.AbstractLaw.llt_abstract (stepLaw μ)
      (Attraction.integrable_stepLaw hcrit) hlaw hmono hatt hε
    filter_upwards [eventually_ge_atTop N] with n hn
    intro k
    simpa only [Attraction.intWalkProb_stepLaw, Attraction.mean_stepLaw hcrit,
      mul_zero, sub_zero] using hN n hn k
  · intro a hmono hpos ha
    exact ⟨slowFactor a θ, isSlowlyVarying_slowFactor hmono hpos ha,
      slowFactor_spec⟩

end DuquesneTheorem.Theorem1
