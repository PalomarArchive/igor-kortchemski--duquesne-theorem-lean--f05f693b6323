/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import DuquesneTheorem.Proofs.Bridge
public import BGW.StableTrees.DiscreteForestPrefixDensity

/-!
# Helpers for `lemma2`

The finite-prefix density is transferred from BGW trees to the integer jump walk through
its stopped excursion. The forest-mass adapters identify the normalizing constants.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.StableTrees ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace DuquesneTheorem

open StableTrees.DiscreteForest

local instance lemma2MeasurableSpaceListInt : MeasurableSpace (List ℤ) := ⊤

local instance lemma2MeasurableSingletonListInt : MeasurableSingletonClass (List ℤ) := ⟨fun _ => trivial⟩

local instance lemma2IsProbJumpSeqLaw (μ : PMF ℕ) : IsProbabilityMeasure (jumpSeqLaw μ) := by
  unfold jumpSeqLaw
  infer_instance

private def lemma2JumpSequence (ω : ℕ → ℕ) : ℕ → ℤ := fun i => (ω i : ℤ) - 1

private theorem lemma2JumpSequence_measurable : Measurable lemma2JumpSequence := by
  unfold lemma2JumpSequence
  apply Measurable.of_eval
  intro i
  fun_prop

private theorem lemma2JumpSeqLaw_eq_map (μ : PMF ℕ) :
    jumpSeqLaw μ = (offspringSeqLaw μ).toMeasure.map lemma2JumpSequence := by
  change Measure.infinitePi (fun _ : ℕ => stepLaw μ) =
    (Measure.infinitePi (fun _ : ℕ => μ.toMeasure)).map lemma2JumpSequence
  unfold lemma2JumpSequence
  rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => μ.toMeasure)
    (f := fun _ : ℕ => fun k : ℕ => (k : ℤ) - 1) (fun _ => by fun_prop)]
  rfl

private theorem lemma2_measurable_walk (k : ℕ) : Measurable (fun ω : ℕ → ℤ => walk ω k) := by
  unfold walk
  fun_prop

private theorem lemma2_measurable_walkPath (n : ℕ) :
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
    (Measurable.of_eval fun i => lemma2_measurable_walk i.val)

private theorem lemma2_hittingTime_eq_nat_iff {j : ℤ} {n : ℕ} (ω : ℕ → ℤ) :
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

private theorem lemma2_measurable_hittingTime (j : ℤ) : Measurable (hittingTime j) := by
  apply ENat.measurable_iff.mpr
  intro n
  have heq : hittingTime j ⁻¹' {(n : ℕ∞)} =
      {ω | walk ω n = -j} ∩ ⋂ k : Fin n, {ω | walk ω k ≠ -j} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter]
    rw [lemma2_hittingTime_eq_nat_iff]
    constructor
    · rintro ⟨hn, hbefore⟩
      exact ⟨hn, fun k => hbefore k k.isLt⟩
    · rintro ⟨hn, hbefore⟩
      exact ⟨hn, fun k hk => hbefore ⟨k, hk⟩⟩
  rw [heq]
  exact ((lemma2_measurable_walk n) (measurableSet_singleton _)).inter
    (MeasurableSet.iInter fun k => ((lemma2_measurable_walk k) (measurableSet_singleton _)).compl)

private theorem lemma2_measurable_walkUntilHit : Measurable walkUntilHit := by
  let g : (ℕ → ℤ) × ℕ → List ℤ := fun p =>
    (List.range (p.2 + 1)).map (walk p.1)
  have hg : Measurable g := measurable_from_prod_countable_left fun n =>
    lemma2_measurable_walkPath (n + 1)
  have htoNat : Measurable (fun ω : ℕ → ℤ => (hittingTime 1 ω).toNat) :=
    (measurable_of_countable ENat.toNat).comp (lemma2_measurable_hittingTime 1)
  exact Measurable.ite
    ((lemma2_measurable_hittingTime 1) (measurableSet_singleton ⊤)) measurable_const
    (hg.comp (measurable_id.prodMk htoNat))

private theorem lemma2_measurable_stoppedPair : Measurable (fun ω : ℕ → ℤ =>
    (walkUntilHit ω, hittingTime 1 ω)) :=
  lemma2_measurable_walkUntilHit.prodMk (lemma2_measurable_hittingTime 1)

private theorem lemma2_hittingTime_jumpSequence {ω : ℕ → ℕ} (hω : LadderFinite ω) :
    hittingTime 1 (lemma2JumpSequence ω) = firstExcursionTime ω := by
  rw [firstExcursionTime, PathTail.hitTime_eq hω]
  apply (lemma2_hittingTime_eq_nat_iff _).mpr
  refine ⟨walk_ladderTime hω 1, fun k hk hwalk => ?_⟩
  have hgt := walk_gt_of_lt_ladderTime hω hk
  change DiscreteForest.walk ω k = -1 at hwalk
  omega

private theorem lemma2_walkUntilHit_jumpSequence {ω : ℕ → ℕ} (hω : LadderFinite ω) :
    walkUntilHit (lemma2JumpSequence ω) = firstExcursionPath ω := by
  have htime := lemma2_hittingTime_jumpSequence hω
  have hne : hittingTime 1 (lemma2JumpSequence ω) ≠ ⊤ := by
    rw [htime, firstExcursionTime, PathTail.hitTime_eq hω]
    exact ENat.natCast_ne_top _
  rw [walkUntilHit]
  simp only [hne, ↓reduceIte]
  rw [htime, firstExcursionPath, firstExcursionTime, PathTail.hitTime_eq hω]
  simp only [ENat.toNat_natCast]
  rfl

private theorem lemma2_stoppedWalk_law {μ : PMF ℕ} {θ : ℝ} (hμ : MainAssumptions μ θ) :
    (jumpSeqLaw μ).map (fun ω => (walkUntilHit ω, hittingTime 1 ω)) =
      (LocallyFinite.bienaymeLaw μ.toMeasure).map (fun τ =>
        (treeLukasiewiczPath τ, ((PathTail.treeIncrements τ).length : ℕ∞))) := by
  rw [lemma2JumpSeqLaw_eq_map,
    Measure.map_map lemma2_measurable_stoppedPair lemma2JumpSequence_measurable]
  apply (Measure.map_congr ?_).trans (firstExcursion_law μ hμ.isCritical hμ.one_ne)
  filter_upwards [ae_ladderFinite μ hμ.isCritical hμ.one_ne] with ω hω
  exact Prod.ext (lemma2_walkUntilHit_jumpSequence hω) (lemma2_hittingTime_jumpSequence hω)

private theorem lemma2_treeIncrements_toLocallyFinite (t : PlaneTree) :
    PathTail.treeIncrements t.toLocallyFinite = t.increments := by
  rw [PathTail.treeIncrements, dite_eq_left t.finiteVertices_toLocallyFinite]
  change (PlaneTree.equivFiniteVertices.symm (PlaneTree.equivFiniteVertices t)).increments = _
  rw [Equiv.symm_apply_apply]

private theorem lemma2_ae_finiteTrees {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1) :
    ∀ᵐ τ ∂(LocallyFinite.bienaymeLaw μ.toMeasure), LocallyFinite.FiniteVertices τ := by
  apply LocallyFinite.ae_finiteVertices_bienaymeLaw
  · rw [lintegral_countable']
    simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using hc.le
  · rw [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
    exact hne

private theorem lemma2_finite_length_mem_sizeEvent {τ : LocallyFinite.Tree} {n : ℕ}
    (hτ : LocallyFinite.FiniteVertices τ) :
    ((PathTail.treeIncrements τ).length : ℕ∞) = (n : ℕ∞) ↔
      τ ∈ LocallyFinite.sizeEvent n := by
  obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).mpr hτ
  simp only [lemma2_treeIncrements_toLocallyFinite, PlaneTree.length_increments,
    ENat.natCast_inj, LocallyFinite.toLocallyFinite_mem_sizeEvent_iff]

private theorem lemma2_exists_eq_of_natWalk_le {j : ℕ} (hj : 1 ≤ j) (ω : ℕ → ℕ)
    {q : ℕ} (hq : DiscreteForest.walk ω q ≤ -(j : ℤ)) :
    ∃ k ≤ q, DiscreteForest.walk ω k = -(j : ℤ) := by
  induction q with
  | zero =>
      simp only [DiscreteForest.walk, Finset.range_zero, Finset.sum_empty] at hq
      omega
  | succ q ih =>
      by_cases heq : DiscreteForest.walk ω (q + 1) = -(j : ℤ)
      · exact ⟨q + 1, le_rfl, heq⟩
      · have hprev : DiscreteForest.walk ω q ≤ -(j : ℤ) := by
          have hnext : DiscreteForest.walk ω (q + 1) =
              DiscreteForest.walk ω q + (ω q : ℤ) - 1 := by
            simp [DiscreteForest.walk, Finset.sum_range_succ]
            ring
          omega
        obtain ⟨k, hkq, hk⟩ := ih hprev
        exact ⟨k, hkq.trans (Nat.le_succ q), hk⟩

private theorem lemma2_hitting_nat_eq_forestHit {j n : ℕ} (hj : 1 ≤ j) (ω : ℕ → ℕ) :
    hittingTime j (lemma2JumpSequence ω) = (n : ℕ∞) ↔ ω ∈ forestHit j n := by
  rw [lemma2_hittingTime_eq_nat_iff]
  change (DiscreteForest.walk ω n = -(j : ℤ) ∧
      ∀ k < n, DiscreteForest.walk ω k ≠ -(j : ℤ)) ↔
    (DiscreteForest.walk ω n = -(j : ℤ) ∧
      ∀ k < n, -(j : ℤ) < DiscreteForest.walk ω k)
  constructor
  · rintro ⟨hn, hbefore⟩
    refine ⟨hn, fun k hk => ?_⟩
    by_contra hlt
    obtain ⟨q, hqk, hq⟩ := lemma2_exists_eq_of_natWalk_le hj ω (le_of_not_gt hlt)
    exact hbefore q (hqk.trans_lt hk) hq
  · rintro ⟨hn, hbefore⟩
    exact ⟨hn, fun k hk hwalk => (ne_of_gt (hbefore k hk)) hwalk⟩

private theorem lemma2_phi_eq_forestMass (μ : PMF ℕ) {j : ℕ} (hj : 1 ≤ j) (r : ℕ) :
    phi μ r j = forestMass μ j r := by
  rw [phi, lemma2JumpSeqLaw_eq_map]
  change ((offspringSeqLaw μ).toMeasure.map lemma2JumpSequence).real
    (hittingTime j ⁻¹' {(r : ℕ∞)}) = forestMass μ j r
  rw [map_measureReal_apply lemma2JumpSequence_measurable
    ((lemma2_measurable_hittingTime j) (measurableSet_singleton (r : ℕ∞)))]
  rw [show (lemma2JumpSequence ⁻¹' (hittingTime j ⁻¹' {(r : ℕ∞)})) = forestHit j r by
    ext ω
    exact lemma2_hitting_nat_eq_forestHit hj ω]
  rw [measureReal_def, forestHit_mass μ hj r]
  rfl

private theorem lemma2_ae_hitting_ne_top {μ : PMF ℕ} {θ : ℝ} (hμ : MainAssumptions μ θ)
    (j : ℕ) : ∀ᵐ ω ∂(jumpSeqLaw μ), hittingTime j ω ≠ ⊤ := by
  rw [lemma2JumpSeqLaw_eq_map]
  change ∀ᵐ ω ∂((offspringSeqLaw μ).toMeasure.map lemma2JumpSequence),
    ω ∈ (hittingTime j ⁻¹' {⊤})ᶜ
  apply (ae_map_iff lemma2JumpSequence_measurable.aemeasurable
    ((lemma2_measurable_hittingTime j) (measurableSet_singleton ⊤)).compl).mpr
  filter_upwards [ae_ladderFinite μ hμ.isCritical hμ.one_ne] with ω hω
  obtain ⟨k, hk⟩ := hω j
  have hle : hittingTime j (lemma2JumpSequence ω) ≤ (k : ℕ∞) := by
    unfold hittingTime
    exact iInf_le_of_le k (iInf_le _ hk)
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle

private theorem lemma2_phiStar_eq_forestTail {μ : PMF ℕ} {θ : ℝ}
    (hμ : MainAssumptions μ θ) {j : ℕ} (hj : 1 ≤ j) (r : ℕ) :
    phiStar μ r j = forestTail μ j r := by
  let P := jumpSeqLaw μ
  let E : ℕ → Set (ℕ → ℤ) := fun k => {ω | hittingTime j ω = (k : ℕ∞)}
  have hEmeas (k : ℕ) : MeasurableSet (E k) :=
    (lemma2_measurable_hittingTime j) (measurableSet_singleton _)
  have hdis : Pairwise (Function.onFun Disjoint (fun k => if r ≤ k then E k else ∅)) := by
    intro a b hab
    simp only [Function.onFun]
    split_ifs <;> try simp
    exact Set.disjoint_left.mpr fun ω ha hb => hab (by
      change hittingTime j ω = (a : ℕ∞) at ha
      change hittingTime j ω = (b : ℕ∞) at hb
      exact_mod_cast ha.symm.trans hb)
  have heq : {ω | (r : ℕ∞) ≤ hittingTime j ω} =ᵐ[P]
      ⋃ k : ℕ, if r ≤ k then E k else ∅ := by
    filter_upwards [lemma2_ae_hitting_ne_top hμ j] with ω hω
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hω
    simp only [Set.mem_iUnion, E]
    rw [← hk]
    apply propext
    constructor
    · intro hr
      refine ⟨k, ?_⟩
      rw [ite_eq_left (by exact_mod_cast hr)]
      exact hk.symm
    · rintro ⟨q, hq⟩
      by_cases hr : r ≤ q
      · rw [ite_eq_left hr] at hq
        have hqk : k = q := by exact_mod_cast hk.trans hq
        subst q
        exact_mod_cast hr
      · rw [ite_eq_right hr] at hq
        exact hq.elim
  rw [phiStar, measureReal_def, measure_congr heq, measure_iUnion hdis (fun k => by
    split_ifs
    · exact hEmeas k
    · exact MeasurableSet.empty), ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  unfold forestTail
  apply tsum_congr
  intro k
  by_cases hk : r ≤ k
  · simp only [hk, ↓reduceIte, Set.indicator_of_mem (Set.mem_Ici.mpr hk)]
    rw [← lemma2_phi_eq_forestMass μ hj k, phi, measureReal_def]
  · simp [hk]

private theorem lemma2_setIntegral_stoppedWalk {μ : PMF ℕ} {θ : ℝ}
    (hμ : MainAssumptions μ θ) {s : Set ℕ∞} (hs : MeasurableSet s) (G : List ℤ → ℝ) :
    ∫ ω in hittingTime 1 ⁻¹' s, G (walkUntilHit ω) ∂(jumpSeqLaw μ) =
      ∫ τ in (fun τ => ((PathTail.treeIncrements τ).length : ℕ∞)) ⁻¹' s,
        G (treeLukasiewiczPath τ) ∂(LocallyFinite.bienaymeLaw μ.toMeasure) := by
  let H : List ℤ × ℕ∞ → ℝ := (Prod.snd ⁻¹' s).indicator fun p => G p.1
  have hG : Measurable G := measurable_of_countable _
  have hH : Measurable H := (hG.comp measurable_fst).indicator (measurable_snd hs)
  have hsω : MeasurableSet (hittingTime 1 ⁻¹' s) :=
    (lemma2_measurable_hittingTime 1) hs
  have hsτ : MeasurableSet
      ((fun τ => ((PathTail.treeIncrements τ).length : ℕ∞)) ⁻¹' s) :=
    (measurable_snd.comp measurable_treePair) hs
  rw [← integral_indicator hsω, ← integral_indicator hsτ]
  change (∫ ω, H (walkUntilHit ω, hittingTime 1 ω) ∂(jumpSeqLaw μ)) =
    ∫ τ, H (treeLukasiewiczPath τ, ((PathTail.treeIncrements τ).length : ℕ∞))
      ∂(LocallyFinite.bienaymeLaw μ.toMeasure)
  rw [← integral_map lemma2_measurable_stoppedPair.aemeasurable hH.aestronglyMeasurable,
    lemma2_stoppedWalk_law hμ,
    integral_map measurable_treePair.aemeasurable hH.aestronglyMeasurable]

private theorem lemma2_lengthExact_ae {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (n : ℕ) :
    {τ | ((PathTail.treeIncrements τ).length : ℕ∞) = (n : ℕ∞)} =ᵐ[
      LocallyFinite.bienaymeLaw μ.toMeasure] LocallyFinite.sizeEvent n := by
  filter_upwards [lemma2_ae_finiteTrees hc hne] with τ hτ
  exact propext (lemma2_finite_length_mem_sizeEvent hτ)

private theorem lemma2_lengthTail_ae {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (n : ℕ) :
    {τ | (n : ℕ∞) ≤ ((PathTail.treeIncrements τ).length : ℕ∞)} =ᵐ[
      LocallyFinite.bienaymeLaw μ.toMeasure] Attraction.sizeGeEvent n := by
  filter_upwards [lemma2_ae_finiteTrees hc hne] with τ hτ
  obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).mpr hτ
  apply propext
  rw [lemma2_treeIncrements_toLocallyFinite, PlaneTree.length_increments]
  change (n : ℕ∞) ≤ ((t.size : ℕ) : ℕ∞) ↔
    (¬LocallyFinite.FiniteVertices t.toLocallyFinite ∨
      n ≤ {u | LocallyFinite.Present t.toLocallyFinite u}.ncard)
  simp only [t.finiteVertices_toLocallyFinite, not_true_eq_false, false_or,
    LocallyFinite.ncard_present_toLocallyFinite]
  exact_mod_cast Iff.rfl

local instance lemma2MeasurableSpaceListNat : MeasurableSpace (List ℕ) := ⊤

local instance lemma2MeasurableSingletonListNat : MeasurableSingletonClass (List ℕ) := ⟨fun _ => trivial⟩

private def lemma2ListPrefix (m : ℕ) (l : List ℤ) : Fin (m + 1) → ℤ :=
  fun i => l.getD i 0

private def lemma2WordPrefix (m : ℕ) (a : List ℕ) : Fin (m + 1) → ℤ :=
  fun i => prefixWalk (a.take i)

private theorem lemma2_walkUntilHit_prefix {m n : ℕ} (hmn : m < n) (ω : ℕ → ℤ)
    (hω : hittingTime 1 ω = (n : ℕ∞)) :
    lemma2ListPrefix m (walkUntilHit ω) = walkPrefix m ω := by
  funext i
  simp [lemma2ListPrefix, walkPrefix, walkUntilHit, hω, List.getD,
    show i.val < n + 1 by omega]

private theorem lemma2_tree_path_prefix {m : ℕ} (τ : LocallyFinite.Tree)
    (hτ : LocallyFinite.FiniteVertices τ) (hlen : (treePrefix m τ).length = m) :
    lemma2ListPrefix m (treeLukasiewiczPath τ) = lemma2WordPrefix m (treePrefix m τ) := by
  obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).mpr hτ
  rw [treePrefix_toLocallyFinite] at hlen ⊢
  have hmt : m ≤ t.size := by
    simp only [List.length_take] at hlen
    have hmtdeg : m ≤ t.degrees.length := by omega
    simpa only [PlaneTree.length_degrees] using hmtdeg
  funext i
  unfold lemma2ListPrefix lemma2WordPrefix treeLukasiewiczPath
  rw [lemma2_treeIncrements_toLocallyFinite]
  have hi : i.val < t.increments.length + 1 := by
    rw [PlaneTree.length_increments]
    omega
  simp only [List.getD, hi, List.getElem?_map, List.getElem?_range,
    Option.map_some, Option.getD_some]
  rw [prefixWalk_eq_sum_steps, PlaneTree.increments, ← List.map_take, List.take_take,
    min_eq_left (Nat.le_of_lt_succ i.isLt)]

private theorem lemma2_tree_good_prefix (t : PlaneTree) (m : ℕ) (hm : m < t.size) :
    (t.degrees.take m).length = m ∧ IsSurvivingPrefix (t.degrees.take m) := by
  have hl : (t.degrees.take m).length = m := by simp [List.length_take, hm.le]
  refine ⟨hl, ?_⟩
  intro i hi
  rw [hl] at hi
  change 0 ≤ prefixWalk ((t.degrees.take m).take i)
  rw [prefixWalk_eq_sum_steps, List.take_take, min_eq_left hi]
  have h := PlaneTree.sum_take_increments_nonneg t (i := i) (by simpa using (hi.trans_lt hm))
  simpa only [PlaneTree.increments, ← List.map_take] using h

private theorem lemma2_ae_tail_finite {μ : PMF ℕ} {θ : ℝ} (hμ : MainAssumptions μ θ)
    (n : ℕ) : ∀ᵐ τ ∂(tailTreeLaw μ n).toMeasure, LocallyFinite.FiniteVertices τ := by
  have hm : LocallyFinite.bienaymeLaw μ.toMeasure
      {τ | LocallyFinite.FiniteVertices τ} = 1 :=
    (mem_ae_iff_prob_eq_one LocallyFinite.measurableSet_finiteVertices).mp
      (lemma2_ae_finiteTrees hμ.isCritical hμ.one_ne)
  have ha := (mem_ae_iff_prob_eq_one LocallyFinite.measurableSet_finiteVertices).mpr hm
  rw [tailTreeLaw_toMeasure μ n
    (bienaymeLaw_sizeGeEvent_ne_zero μ hμ.isCritical hμ.one_ne n)]
  exact cond_absolutelyContinuous.ae_le ha

private theorem lemma2_ae_tail_good_prefix {μ : PMF ℕ} {θ : ℝ}
    (hμ : MainAssumptions μ θ) {n m : ℕ} (hmn : m < n) :
    ∀ᵐ τ ∂(tailTreeLaw μ n).toMeasure,
      (treePrefix m τ).length = m ∧ IsSurvivingPrefix (treePrefix m τ) := by
  have hs : ∀ᵐ τ ∂(tailTreeLaw μ n).toMeasure, τ ∈ Attraction.sizeGeEvent n := by
    rw [tailTreeLaw_toMeasure μ n
      (bienaymeLaw_sizeGeEvent_ne_zero μ hμ.isCritical hμ.one_ne n)]
    exact ae_cond_mem (DiscreteForest.measurableSet_sizeGeEvent n)
  filter_upwards [lemma2_ae_tail_finite hμ n, hs] with τ hτ hsτ
  obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).mpr hτ
  have hnt : n ≤ t.size := by
    have hh := hsτ.resolve_left (not_not_intro t.finiteVertices_toLocallyFinite)
    simpa only [LocallyFinite.ncard_present_toLocallyFinite] using hh
  rw [treePrefix_toLocallyFinite]
  exact lemma2_tree_good_prefix t m (hmn.trans_le hnt)

private theorem lemma2_exact_prefix_integral {μ : PMF ℕ} {n m : ℕ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1) (hn : Admissible μ n) (hmn : m < n)
    (F : List ℕ → ℝ) :
    ∫ τ, F (treePrefix m τ) ∂(exactTreeLaw μ n).toMeasure =
      ∫ τ, F (treePrefix m τ) * (prefixDensity μ n m (treePrefix m τ)).toReal
        ∂(tailTreeLaw μ n).toMeasure := by
  have hF : Measurable F := measurable_of_countable _
  have hmap : (exactTreeLaw μ n).toMeasure.map (treePrefix m) =
      ((tailTreeLaw μ n).toMeasure.map (treePrefix m)).withDensity
        (prefixDensity μ n m) := by
    ext S hS
    rw [Measure.map_apply (measurable_treePrefix m) hS,
      withDensity_apply _ hS,
      exactTreeLaw_prefix_eq_lintegral μ hc hne hn hmn S,
      setLIntegral_map hS (measurable_of_countable _) (measurable_treePrefix m)]
  rw [← integral_map (measurable_treePrefix m).aemeasurable hF.aestronglyMeasurable,
    hmap, integral_withDensity_eq_integral_toReal_smul (measurable_of_countable _)
      (ae_of_all _ fun a => by unfold prefixDensity; split_ifs <;> simp)]
  simp only [smul_eq_mul, mul_comm]
  have hFd : Measurable (fun a => F a * (prefixDensity μ n m a).toReal) :=
    hF.mul (ENNReal.measurable_toReal.comp (measurable_of_countable _))
  rw [← integral_map (measurable_treePrefix m).aemeasurable hFd.aestronglyMeasurable]

noncomputable def lemma2Ratio (μ : PMF ℕ) (n m : ℕ) (v : Fin (m + 1) → ℤ) : ℝ :=
  (phi μ (n - m) (v ⟨m, Nat.lt_succ_self m⟩ + 1) / phi μ n 1) /
    (phiStar μ (n - m) (v ⟨m, Nat.lt_succ_self m⟩ + 1) / phiStar μ n 1)

private theorem lemma2_exactPrefixWeight_nonneg (μ : PMF ℕ) (n m j : ℕ) :
    0 ≤ exactPrefixWeight μ n m j := by
  have htail (j r : ℕ) : 0 ≤ forestTail μ j r := by
    apply tsum_nonneg
    intro k
    exact Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _
  exact mul_nonneg (div_nonneg ENNReal.toReal_nonneg (htail _ _))
    (div_nonneg (htail _ _) ENNReal.toReal_nonneg)

private theorem lemma2_density_toReal {μ : PMF ℕ} {θ : ℝ}
    (hμ : MainAssumptions μ θ) {n m : ℕ} {a : List ℕ}
    (ha : a.length = m) (hs : IsSurvivingPrefix a) :
    (prefixDensity μ n m a).toReal = lemma2Ratio μ n m (lemma2WordPrefix m a) := by
  rw [prefixDensity, ite_eq_left ⟨ha, hs⟩,
    ENNReal.toReal_ofReal (lemma2_exactPrefixWeight_nonneg μ n m (prefixStack a))]
  have hw : lemma2WordPrefix m a ⟨m, Nat.lt_succ_self m⟩ + 1 = (prefixStack a : ℤ) := by
    change prefixWalk (a.take m) + 1 = (prefixStack a : ℤ)
    rw [← ha, List.take_length, prefixStack_cast hs]
  rw [lemma2Ratio, hw, lemma2_phi_eq_forestMass μ (prefixStack_pos hs),
    lemma2_phiStar_eq_forestTail hμ (prefixStack_pos hs),
    show phi μ n 1 = forestMass μ 1 n by
      simpa using lemma2_phi_eq_forestMass μ (j := 1) le_rfl n,
    show phiStar μ n 1 = forestTail μ 1 n by
      simpa using lemma2_phiStar_eq_forestTail hμ (j := 1) le_rfl n]
  unfold exactPrefixWeight
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

private theorem lemma2_tree_identity {μ : PMF ℕ} {θ : ℝ}
    (hμ : MainAssumptions μ θ) {n m : ℕ} (hn : Admissible μ n) (hmn : m < n)
    (f : (Fin (m + 1) → ℤ) → ℝ) :
    ∫ τ, f (lemma2WordPrefix m (treePrefix m τ))
        ∂(LocallyFinite.bienaymeLaw μ.toMeasure)[|LocallyFinite.sizeEvent n] =
      ∫ τ, f (lemma2WordPrefix m (treePrefix m τ)) *
          lemma2Ratio μ n m (lemma2WordPrefix m (treePrefix m τ))
        ∂(LocallyFinite.bienaymeLaw μ.toMeasure)[|Attraction.sizeGeEvent n] := by
  rw [← exactTreeLaw_toMeasure μ n hn, ← tailTreeLaw_toMeasure μ n
    (bienaymeLaw_sizeGeEvent_ne_zero μ hμ.isCritical hμ.one_ne n),
    lemma2_exact_prefix_integral hμ.isCritical hμ.one_ne hn hmn
      (fun a => f (lemma2WordPrefix m a))]
  apply integral_congr_ae
  filter_upwards [lemma2_ae_tail_good_prefix hμ hmn] with τ hτ
  rw [lemma2_density_toReal hμ hτ.1 hτ.2]

private theorem lemma2_good_of_exact {m n : ℕ} (hmn : m < n) {τ : LocallyFinite.Tree}
    (hτ : τ ∈ LocallyFinite.sizeEvent n) :
    LocallyFinite.FiniteVertices τ ∧
      ((treePrefix m τ).length = m ∧ IsSurvivingPrefix (treePrefix m τ)) := by
  obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).mpr hτ.1
  have hsize : t.size = n := (LocallyFinite.toLocallyFinite_mem_sizeEvent_iff t n).mp hτ
  rw [treePrefix_toLocallyFinite]
  exact ⟨t.finiteVertices_toLocallyFinite, lemma2_tree_good_prefix t m (by omega)⟩

private theorem lemma2_good_of_tail {m n : ℕ} (hmn : m < n) {τ : LocallyFinite.Tree}
    (hτ : LocallyFinite.FiniteVertices τ) (hs : τ ∈ Attraction.sizeGeEvent n) :
    (treePrefix m τ).length = m ∧ IsSurvivingPrefix (treePrefix m τ) := by
  obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).mpr hτ
  have hnt : n ≤ t.size := by
    have hh := hs.resolve_left (not_not_intro t.finiteVertices_toLocallyFinite)
    simpa only [LocallyFinite.ncard_present_toLocallyFinite] using hh
  rw [treePrefix_toLocallyFinite]
  exact lemma2_tree_good_prefix t m (hmn.trans_le hnt)

private theorem lemma2_integral_cond {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (s : Set Ω) (F : Ω → ℝ) :
    ∫ x, F x ∂P[|s] = (P s).toReal⁻¹ * ∫ x in s, F x ∂P := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]

private theorem lemma2_exact_restricted_integral {μ : PMF ℕ} {θ : ℝ}
    (hμ : MainAssumptions μ θ) {n m : ℕ} (hmn : m < n)
    (f : (Fin (m + 1) → ℤ) → ℝ) :
    ∫ ω in {ω | hittingTime 1 ω = (n : ℕ∞)}, f (walkPrefix m ω) ∂(jumpSeqLaw μ) =
      ∫ τ in LocallyFinite.sizeEvent n, f (lemma2WordPrefix m (treePrefix m τ))
        ∂(LocallyFinite.bienaymeLaw μ.toMeasure) := by
  calc
    _ = ∫ ω in {ω | hittingTime 1 ω = (n : ℕ∞)},
          f (lemma2ListPrefix m (walkUntilHit ω)) ∂(jumpSeqLaw μ) := by
      apply setIntegral_congr_ae ((lemma2_measurable_hittingTime 1) (measurableSet_singleton _))
      apply Filter.Eventually.of_forall
      intro ω hω
      exact congrArg f (lemma2_walkUntilHit_prefix hmn ω hω).symm
    _ = ∫ τ in {τ | ((PathTail.treeIncrements τ).length : ℕ∞) = (n : ℕ∞)},
          f (lemma2ListPrefix m (treeLukasiewiczPath τ))
        ∂(LocallyFinite.bienaymeLaw μ.toMeasure) :=
      lemma2_setIntegral_stoppedWalk hμ (measurableSet_singleton (n : ℕ∞))
        (fun l => f (lemma2ListPrefix m l))
    _ = ∫ τ in LocallyFinite.sizeEvent n,
          f (lemma2ListPrefix m (treeLukasiewiczPath τ))
        ∂(LocallyFinite.bienaymeLaw μ.toMeasure) :=
      setIntegral_congr_set (lemma2_lengthExact_ae hμ.isCritical hμ.one_ne n)
    _ = _ := by
      apply setIntegral_congr_ae (LocallyFinite.measurableSet_sizeEvent n)
      apply Filter.Eventually.of_forall
      intro τ hτ
      obtain ⟨hfin, hgood⟩ := lemma2_good_of_exact hmn hτ
      exact congrArg f (lemma2_tree_path_prefix τ hfin hgood.1)

private theorem lemma2_tail_restricted_integral {μ : PMF ℕ} {θ : ℝ}
    (hμ : MainAssumptions μ θ) {n m : ℕ} (hmn : m < n)
    (f : (Fin (m + 1) → ℤ) → ℝ) :
    ∫ ω in {ω | (n : ℕ∞) ≤ hittingTime 1 ω},
        f (walkPrefix m ω) * lemma2Ratio μ n m (walkPrefix m ω) ∂(jumpSeqLaw μ) =
      ∫ τ in Attraction.sizeGeEvent n,
        f (lemma2WordPrefix m (treePrefix m τ)) *
          lemma2Ratio μ n m (lemma2WordPrefix m (treePrefix m τ))
        ∂(LocallyFinite.bienaymeLaw μ.toMeasure) := by
  have htail : MeasurableSet {ω : ℕ → ℤ | (n : ℕ∞) ≤ hittingTime 1 ω} :=
    (lemma2_measurable_hittingTime 1) MeasurableSet.of_discrete
  calc
    _ = ∫ ω in {ω | (n : ℕ∞) ≤ hittingTime 1 ω},
          f (lemma2ListPrefix m (walkUntilHit ω)) *
            lemma2Ratio μ n m (lemma2ListPrefix m (walkUntilHit ω)) ∂(jumpSeqLaw μ) := by
      apply setIntegral_congr_ae htail
      have hfinite : ∀ᵐ ω ∂(jumpSeqLaw μ), hittingTime 1 ω ≠ ⊤ := by
        simpa using lemma2_ae_hitting_ne_top hμ 1
      filter_upwards [hfinite] with ω hfin
      intro hω
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin
      rw [← hk] at hω
      have hmk : m < k := hmn.trans_le (by exact_mod_cast hω)
      have hpre := lemma2_walkUntilHit_prefix hmk ω hk.symm
      unfold lemma2Ratio
      rw [← hpre]
    _ = ∫ τ in {τ | (n : ℕ∞) ≤ ((PathTail.treeIncrements τ).length : ℕ∞)},
          f (lemma2ListPrefix m (treeLukasiewiczPath τ)) *
            lemma2Ratio μ n m (lemma2ListPrefix m (treeLukasiewiczPath τ))
        ∂(LocallyFinite.bienaymeLaw μ.toMeasure) :=
      lemma2_setIntegral_stoppedWalk hμ MeasurableSet.of_discrete
        (fun l => f (lemma2ListPrefix m l) * lemma2Ratio μ n m (lemma2ListPrefix m l))
    _ = ∫ τ in Attraction.sizeGeEvent n,
          f (lemma2ListPrefix m (treeLukasiewiczPath τ)) *
            lemma2Ratio μ n m (lemma2ListPrefix m (treeLukasiewiczPath τ))
        ∂(LocallyFinite.bienaymeLaw μ.toMeasure) :=
      setIntegral_congr_set (lemma2_lengthTail_ae hμ.isCritical hμ.one_ne n)
    _ = _ := by
      apply setIntegral_congr_ae (DiscreteForest.measurableSet_sizeGeEvent n)
      filter_upwards [lemma2_ae_finiteTrees hμ.isCritical hμ.one_ne] with τ hfin
      intro hτ
      have hgood := lemma2_good_of_tail hmn hfin hτ
      have hpath := lemma2_tree_path_prefix τ hfin hgood.1
      unfold lemma2Ratio
      rw [hpath]

/-- Proof of `DuquesneTheorem.lemma2`. -/
theorem lemma2_main {μ : PMF ℕ} {θ : ℝ} (hμ : MainAssumptions μ θ) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) (hpos : phi μ n 1 ≠ 0)
    (f : (Fin (⌊a * n⌋₊ + 1) → ℤ) → ℝ) :
    ∫ ω, f (walkPrefix ⌊a * n⌋₊ ω) ∂(jumpSeqLaw μ)[|{ω | hittingTime 1 ω = n}] =
      ∫ ω, f (walkPrefix ⌊a * n⌋₊ ω) * lemma2Ratio μ n ⌊a * n⌋₊ (walkPrefix ⌊a * n⌋₊ ω)
        ∂(jumpSeqLaw μ)[|{ω | (n : ℕ∞) ≤ hittingTime 1 ω}] := by
  let m := ⌊a * n⌋₊
  have hnpos : 0 < n := by omega
  have hmn : m < n := by
    apply (Nat.floor_lt (mul_nonneg ha.1.le (Nat.cast_nonneg n))).mpr
    exact mul_lt_of_lt_one_left (by exact_mod_cast hnpos) ha.2
  have hphi : 0 < phi μ n 1 := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpos)
  have hmass : 0 < forestMass μ 1 n := by
    rw [← show phi μ n 1 = forestMass μ 1 n by
      simpa using lemma2_phi_eq_forestMass μ (j := 1) le_rfl n]
    exact hphi
  have hnad : Admissible μ n := (admissible_iff_forestWeight_pos μ n).mpr hmass
  have hL := lemma2_exact_restricted_integral hμ hmn f
  have hR := lemma2_tail_restricted_integral hμ hmn f
  rw [lemma2_integral_cond, lemma2_integral_cond]
  change (phi μ n 1)⁻¹ * _ = (phiStar μ n 1)⁻¹ * _
  rw [hL, hR]
  have hsize : ((LocallyFinite.bienaymeLaw μ.toMeasure)
      (LocallyFinite.sizeEvent n)).toReal = phi μ n 1 := by
    change (LocallyFinite.bienaymeLaw μ.toMeasure).real (LocallyFinite.sizeEvent n) = _
    rw [← forestMass_one_eq_sizeProb]
    have hφ : phi μ n 1 = forestMass μ 1 n := by
      simpa using lemma2_phi_eq_forestMass μ (j := 1) le_rfl n
    exact hφ.symm
  have htail : ((LocallyFinite.bienaymeLaw μ.toMeasure)
      (Attraction.sizeGeEvent n)).toReal = phiStar μ n 1 := by
    change (LocallyFinite.bienaymeLaw μ.toMeasure).real (Attraction.sizeGeEvent n) = _
    rw [← forestTail_one_eq_sizeGe hμ.isCritical hμ.one_ne n]
    have hφ : phiStar μ n 1 = forestTail μ 1 n := by
      simpa using lemma2_phiStar_eq_forestTail hμ (j := 1) le_rfl n
    exact hφ.symm
  rw [← hsize, ← htail]
  rw [← lemma2_integral_cond, ← lemma2_integral_cond]
  exact lemma2_tree_identity hμ hnad hmn f

end DuquesneTheorem
