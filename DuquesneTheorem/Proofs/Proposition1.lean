/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import DuquesneTheorem.Defs

/-!
# Helpers for `proposition1`

The first excursion of the offspring-minus-one walk is transported to the integer jump walk.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.StableTrees ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace DuquesneTheorem

open StableTrees.DiscreteForest

local instance : MeasurableSpace (List ℤ) := ⊤

local instance : MeasurableSingletonClass (List ℤ) := ⟨fun _ => trivial⟩

private def jumpSequence (ω : ℕ → ℕ) : ℕ → ℤ := fun i => (ω i : ℤ) - 1

private theorem jumpSequence_measurable : Measurable jumpSequence := by
  unfold jumpSequence
  apply Measurable.of_eval
  intro i
  fun_prop

private theorem jumpSeqLaw_eq_map (μ : PMF ℕ) :
    jumpSeqLaw μ = (offspringSeqLaw μ).toMeasure.map jumpSequence := by
  change Measure.infinitePi (fun _ : ℕ => stepLaw μ) =
    (Measure.infinitePi (fun _ : ℕ => μ.toMeasure)).map jumpSequence
  unfold jumpSequence
  rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => μ.toMeasure)
    (f := fun _ : ℕ => fun k : ℕ => (k : ℤ) - 1) (fun _ => by fun_prop)]
  rfl

private theorem apply_one_ne_one_of_domain {μ : PMF ℕ} {θ : ℝ}
    (hμ : InDomainOfAttraction μ θ) : μ 1 ≠ 1 := by
  intro hone
  have hsupp : μ.support = {1} := (PMF.apply_eq_one_iff μ 1).mp hone
  rcases hμ with hvar | ⟨L, hL, htail⟩
  · have hzero : offspringVariance μ = 0 := by
      unfold offspringVariance
      rw [ENNReal.tsum_eq_zero]
      intro k
      by_cases hk : k = 1
      · subst k
        simp
      · have hk0 : μ k = 0 := (PMF.apply_eq_zero_iff μ k).mpr (by simp [hsupp, hk])
        simp [hk0]
    rw [hzero] at hvar
    exact (lt_irrefl 0 hvar.2.1)
  · have hpos : ∀ᶠ j : ℕ in atTop, 0 < L j :=
      tendsto_natCast_atTop_atTop.eventually hL.2.2.1
    obtain ⟨j, hjpos, hj⟩ := (hpos.and (eventually_ge_atTop 2)).exists
    have hzero : μ.toMeasure (Set.Ici j) = 0 := by
      apply (PMF.toMeasure_apply_eq_zero_iff μ measurableSet_Ici).mpr
      rw [hsupp]
      simp only [Set.disjoint_singleton_left, Set.mem_Ici]
      omega
    have ht := htail j (by omega)
    rw [hzero] at ht
    simp only [ENNReal.toReal_zero] at ht
    have hpow : 0 < (j : ℝ) ^ (-θ) := Real.rpow_pos_of_pos (by positivity) _
    have : 0 < (j : ℝ) ^ (-θ) * L j := mul_pos hpow hjpos
    linarith

private theorem measurable_walk (k : ℕ) : Measurable (fun ω : ℕ → ℤ => walk ω k) := by
  unfold walk
  fun_prop

private theorem measurable_walkPath (n : ℕ) :
    Measurable (fun ω : ℕ → ℤ => (List.range n).map (walk ω)) := by
  have heq : (fun ω : ℕ → ℤ => (List.range n).map (walk ω)) =
      (fun a : Fin n → ℤ => List.ofFn a) ∘ (fun ω i => walk ω i.val) := by
    funext ω
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp
  rw [heq]
  exact (measurable_of_countable _).comp
    (Measurable.of_eval fun i => measurable_walk i.val)

private theorem hittingTime_eq_nat_iff {j : ℤ} {n : ℕ} (ω : ℕ → ℤ) :
    hittingTime j ω = (n : ℕ∞) ↔
      walk ω n = -j ∧ ∀ k < n, walk ω k ≠ -j := by
  unfold hittingTime
  change (⨅ n ∈ {n : ℕ | walk ω n = -j}, (n : ℕ∞)) = (n : ℕ∞) ↔ _
  rw [← iInf_subtype'']
  constructor
  · intro h
    obtain ⟨⟨⟨k, hk⟩, hkeq⟩, hlower⟩ := ENat.iInf_eq_natCast_iff.mp h
    have hkn : k = n := by exact_mod_cast hkeq
    subst k
    refine ⟨hk, fun q hq hqwalk => ?_⟩
    have hqn := hlower ⟨q, hqwalk⟩
    exact (not_le_of_gt (by exact_mod_cast hq)) hqn
  · rintro ⟨hn, hbefore⟩
    apply ENat.iInf_eq_natCast_iff.mpr
    refine ⟨⟨⟨n, hn⟩, rfl⟩, ?_⟩
    rintro ⟨k, hk⟩
    by_contra hnk
    have hkn : k < n := by exact_mod_cast (lt_of_not_ge hnk)
    exact hbefore k hkn hk

private theorem measurable_hittingTime (j : ℤ) : Measurable (hittingTime j) := by
  apply ENat.measurable_iff.mpr
  intro n
  have heq : hittingTime j ⁻¹' {(n : ℕ∞)} =
      {ω | walk ω n = -j} ∩ ⋂ k : Fin n, {ω | walk ω k ≠ -j} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hittingTime_eq_nat_iff]
    constructor
    · rintro ⟨hn, hbefore⟩
      exact ⟨hn, fun k => hbefore k k.isLt⟩
    · rintro ⟨hn, hbefore⟩
      exact ⟨hn, fun k hk => hbefore ⟨k, hk⟩⟩
  rw [heq]
  exact ((measurable_walk n) (measurableSet_singleton _)).inter
    (MeasurableSet.iInter fun k => ((measurable_walk k) (measurableSet_singleton _)).compl)

private theorem measurable_walkUntilHit : Measurable walkUntilHit := by
  let f : (ℕ → ℤ) × ℕ → List ℤ := fun p =>
    (List.range (p.2 + 1)).map (walk p.1)
  have hf : Measurable f := measurable_from_prod_countable_left fun n =>
    measurable_walkPath (n + 1)
  have htoNat : Measurable (fun ω : ℕ → ℤ => (hittingTime 1 ω).toNat) :=
    (measurable_of_countable ENat.toNat).comp (measurable_hittingTime 1)
  exact Measurable.ite
    ((measurable_hittingTime 1) (measurableSet_singleton ⊤)) measurable_const
    (hf.comp (measurable_id.prodMk htoNat))

private theorem measurable_stoppedPair : Measurable (fun ω : ℕ → ℤ =>
    (walkUntilHit ω, hittingTime 1 ω)) :=
  measurable_walkUntilHit.prodMk (measurable_hittingTime 1)

private theorem hittingTime_jumpSequence {ω : ℕ → ℕ} (hω : LadderFinite ω) :
    hittingTime 1 (jumpSequence ω) = firstExcursionTime ω := by
  rw [firstExcursionTime, PathTail.hitTime_eq hω]
  apply (hittingTime_eq_nat_iff _).mpr
  refine ⟨walk_ladderTime hω 1, fun k hk hwalk => ?_⟩
  have hgt := walk_gt_of_lt_ladderTime hω hk
  change DiscreteForest.walk ω k = -1 at hwalk
  omega

private theorem walkUntilHit_jumpSequence {ω : ℕ → ℕ} (hω : LadderFinite ω) :
    walkUntilHit (jumpSequence ω) = firstExcursionPath ω := by
  have htime := hittingTime_jumpSequence hω
  have hne : hittingTime 1 (jumpSequence ω) ≠ ⊤ := by
    rw [htime, firstExcursionTime, PathTail.hitTime_eq hω]
    exact ENat.natCast_ne_top _
  rw [walkUntilHit]
  simp only [hne, ↓reduceIte]
  rw [htime, firstExcursionPath, firstExcursionTime, PathTail.hitTime_eq hω]
  simp only [ENat.toNat_natCast]
  rfl

private theorem treeIncrements_toLocallyFinite (t : PlaneTree) :
    PathTail.treeIncrements t.toLocallyFinite = t.increments := by
  rw [PathTail.treeIncrements, dite_eq_left t.finiteVertices_toLocallyFinite]
  change (PlaneTree.equivFiniteVertices.symm (PlaneTree.equivFiniteVertices t)).increments = _
  rw [Equiv.symm_apply_apply]

private theorem finite_length_mem_sizeEvent {τ : LocallyFinite.Tree} {n : ℕ}
    (hτ : LocallyFinite.FiniteVertices τ) :
    ((PathTail.treeIncrements τ).length : ℕ∞) = (n : ℕ∞) ↔ τ ∈ LocallyFinite.sizeEvent n := by
  obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).mpr hτ
  simp only [treeIncrements_toLocallyFinite, PlaneTree.length_increments,
    ENat.natCast_inj, LocallyFinite.toLocallyFinite_mem_sizeEvent_iff]

private theorem ae_finiteTrees {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1) :
    ∀ᵐ τ ∂(LocallyFinite.bienaymeLaw μ.toMeasure), LocallyFinite.FiniteVertices τ := by
  apply LocallyFinite.ae_finiteVertices_bienaymeLaw
  · rw [lintegral_countable']
    simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using hc.le
  · rw [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
    exact hne

/-- Proof of `DuquesneTheorem.proposition1`. -/
theorem proposition1_proof {μ : PMF ℕ} {θ : ℝ} (hμ : MainAssumptions μ θ) :
    (∀ l : List ℤ, (jumpSeqLaw μ).real {ω | hittingTime 1 ω ≠ ⊤ ∧ walkUntilHit ω = l} =
        (LocallyFinite.bienaymeLaw μ.toMeasure).real
          {τ | LocallyFinite.FiniteVertices τ ∧ DiscreteForest.treeLukasiewiczPath τ = l}) ∧
      ∀ n : ℕ, (jumpSeqLaw μ).real {ω | hittingTime 1 ω = n} =
        (LocallyFinite.bienaymeLaw μ.toMeasure).real (LocallyFinite.sizeEvent n) := by
  have hc : IsCritical μ := hμ.critical
  have hne : μ 1 ≠ 1 := apply_one_ne_one_of_domain hμ.domain
  have htreeFinite := ae_finiteTrees hc hne
  have hjoint : (jumpSeqLaw μ).map (fun ω => (walkUntilHit ω, hittingTime 1 ω)) =
      (LocallyFinite.bienaymeLaw μ.toMeasure).map (fun τ =>
        (DiscreteForest.treeLukasiewiczPath τ,
          ((PathTail.treeIncrements τ).length : ℕ∞))) := by
    rw [jumpSeqLaw_eq_map, Measure.map_map measurable_stoppedPair jumpSequence_measurable]
    apply (Measure.map_congr ?_).trans (firstExcursion_law μ hc hne)
    filter_upwards [ae_ladderFinite μ hc hne] with ω hω
    exact Prod.ext (walkUntilHit_jumpSequence hω) (hittingTime_jumpSequence hω)
  constructor
  · intro l
    let S : Set (List ℤ × ℕ∞) := {p | p.2 ≠ ⊤ ∧ p.1 = l}
    have hS : MeasurableSet S :=
      ((measurable_snd (measurableSet_singleton ⊤)).compl.inter
        (measurable_fst (measurableSet_singleton l)))
    have hj := congrArg (fun M : Measure (List ℤ × ℕ∞) => M S) hjoint
    rw [Measure.map_apply measurable_stoppedPair hS,
      Measure.map_apply measurable_treePair hS] at hj
    have hjr := congrArg ENNReal.toReal hj
    change (jumpSeqLaw μ).real ((fun ω => (walkUntilHit ω, hittingTime 1 ω)) ⁻¹' S) =
      (LocallyFinite.bienaymeLaw μ.toMeasure).real ((fun τ =>
        (DiscreteForest.treeLukasiewiczPath τ,
          ((PathTail.treeIncrements τ).length : ℕ∞))) ⁻¹' S) at hjr
    have hleft : (jumpSeqLaw μ).real
        ((fun ω => (walkUntilHit ω, hittingTime 1 ω)) ⁻¹' S) =
        (jumpSeqLaw μ).real {ω | hittingTime 1 ω ≠ ⊤ ∧ walkUntilHit ω = l} := rfl
    have hright : (LocallyFinite.bienaymeLaw μ.toMeasure).real
        ((fun τ => (DiscreteForest.treeLukasiewiczPath τ,
          ((PathTail.treeIncrements τ).length : ℕ∞))) ⁻¹' S) =
        (LocallyFinite.bienaymeLaw μ.toMeasure).real
          {τ | DiscreteForest.treeLukasiewiczPath τ = l} := by
      congr 1
      ext τ
      simp [S, ENat.natCast_ne_top]
    rw [hleft, hright] at hjr
    rw [hjr]
    apply measureReal_congr
    filter_upwards [htreeFinite] with τ hτ
    simp [hτ]
  · intro n
    let S : Set (List ℤ × ℕ∞) := {p | p.2 = (n : ℕ∞)}
    have hS : MeasurableSet S := measurable_snd (measurableSet_singleton (n : ℕ∞))
    have hj := congrArg (fun M : Measure (List ℤ × ℕ∞) => M S) hjoint
    rw [Measure.map_apply measurable_stoppedPair hS,
      Measure.map_apply measurable_treePair hS] at hj
    have hjr := congrArg ENNReal.toReal hj
    change (jumpSeqLaw μ).real ((fun ω => (walkUntilHit ω, hittingTime 1 ω)) ⁻¹' S) =
      (LocallyFinite.bienaymeLaw μ.toMeasure).real ((fun τ =>
        (DiscreteForest.treeLukasiewiczPath τ,
          ((PathTail.treeIncrements τ).length : ℕ∞))) ⁻¹' S) at hjr
    have hleft : (jumpSeqLaw μ).real
        ((fun ω => (walkUntilHit ω, hittingTime 1 ω)) ⁻¹' S) =
        (jumpSeqLaw μ).real {ω | hittingTime 1 ω = n} := rfl
    have hright : (LocallyFinite.bienaymeLaw μ.toMeasure).real
        ((fun τ => (DiscreteForest.treeLukasiewiczPath τ,
          ((PathTail.treeIncrements τ).length : ℕ∞))) ⁻¹' S) =
        (LocallyFinite.bienaymeLaw μ.toMeasure).real
          {τ | ((PathTail.treeIncrements τ).length : ℕ∞) = n} := rfl
    rw [hleft, hright] at hjr
    rw [hjr]
    apply measureReal_congr
    filter_upwards [htreeFinite] with τ hτ
    exact propext (finite_length_mem_sizeEvent (n := n) hτ)

end DuquesneTheorem
