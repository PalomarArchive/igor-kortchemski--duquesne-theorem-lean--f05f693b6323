/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import DuquesneTheorem.Proofs.Bridge

/-!
# Helpers for `theorem2`

The paper's terminal convention for the Łukasiewicz path differs from the library's by one
closing jump. This module transfers the library's joint tail-conditioned limit to that convention.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.StableTrees ProbabilityTheory
open scoped NNReal ENNReal

namespace DuquesneTheorem.Theorem2

open BGW.Probability.RealWalk BGW.Skorokhod

local instance instMeasurableSpaceListInt : MeasurableSpace (List ℤ) := ⊤
local instance : MeasurableSingletonClass (List ℤ) := ⟨fun _ => trivial⟩

private theorem treeIncrements_toLocallyFinite (t : PlaneTree) :
    PathTail.treeIncrements t.toLocallyFinite = t.increments := by
  rw [PathTail.treeIncrements, dite_eq_left t.finiteVertices_toLocallyFinite]
  change (PlaneTree.equivFiniteVertices.symm (PlaneTree.equivFiniteVertices t)).increments = _
  rw [Equiv.symm_apply_apply]

private theorem measurable_treeIncrements : Measurable PathTail.treeIncrements := by
  apply measurable_to_countable'
  intro a
  have heq : PathTail.treeIncrements ⁻¹' {a} =
      PlaneTree.toLocallyFinite '' {t | t.increments = a} ∪
        if a = [] then {τ | LocallyFinite.FiniteVertices τ}ᶜ else ∅ := by
    ext τ
    by_cases hτ : LocallyFinite.FiniteVertices τ
    · obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).mpr hτ
      simp [treeIncrements_toLocallyFinite, t.finiteVertices_toLocallyFinite,
        PlaneTree.toLocallyFinite_injective.eq_iff]
    · have himage : τ ∉ PlaneTree.toLocallyFinite '' {t | t.increments = a} := by
        rintro ⟨t, _, rfl⟩
        exact hτ t.finiteVertices_toLocallyFinite
      simp only [Set.mem_preimage, Set.mem_singleton_iff, PathTail.treeIncrements,
        dite_eq_right hτ, Set.mem_union, himage, false_or]
      by_cases ha : a = [] <;> simp [ha, hτ]
  rw [heq]
  apply ((Set.to_countable _).image _).measurableSet.union
  split_ifs
  · exact LocallyFinite.measurableSet_finiteVertices.compl
  · exact MeasurableSet.empty

private theorem measurable_paperIncrementSeq : Measurable paperIncrementSeq := by
  apply Measurable.of_eval
  intro i
  exact (measurable_of_countable (fun a : List ℤ =>
    if i < a.length then (a.getD i 0 : ℝ) else if i = a.length then 1 else 0)).comp
      measurable_treeIncrements

private theorem measurable_paperLukasiewiczPath (B : ℕ → ℝ) (n : ℕ) (T : ℝ≥0) :
    Measurable (paperLukasiewiczPath B n T) := by
  exact (measurable_realStepPath (T : ℝ) n (B n)).comp measurable_paperIncrementSeq

/-- The paper's path and the library's tree path differ by at most one closing jump. -/
private theorem paperLukasiewiczPath_close_error (B : ℕ → ℝ) (n : ℕ) (T : ℝ≥0)
    (τ : LocallyFinite.Tree) (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    |paperLukasiewiczPath B n T τ t - PathTail.treePrefixPath B n T τ t| ≤ |1 / B n| := by
  classical
  rw [paperLukasiewiczPath, PathTail.treePrefixPath, realStepPath_apply, realStepPath_apply,
    ← sub_div]
  have hdiff (i : ℕ) : paperIncrementSeq τ i - PathTail.treeIncrementSeq τ i =
      if i = (PathTail.treeIncrements τ).length then 1 else 0 := by
    by_cases hi : i < (PathTail.treeIncrements τ).length
    · have hik : i ≠ (PathTail.treeIncrements τ).length := ne_of_lt hi
      simp [paperIncrementSeq, PathTail.treeIncrementSeq, hi, hik]
    · by_cases hik : i = (PathTail.treeIncrements τ).length
      · subst i
        simp [paperIncrementSeq, PathTail.treeIncrementSeq]
      · have hout : (PathTail.treeIncrements τ).length ≤ i := by omega
        simp [paperIncrementSeq, PathTail.treeIncrementSeq, hi, hik]
  simp only [partialSum]
  rw [← Finset.sum_sub_distrib]
  simp_rw [hdiff]
  rw [Finset.sum_ite_eq']
  split_ifs <;> simp

private theorem dist_paperLukasiewiczPath_treePrefixPath_le (B : ℕ → ℝ) (n : ℕ) (T : ℝ≥0)
    (τ : LocallyFinite.Tree) :
    dist (paperLukasiewiczPath B n T τ) (PathTail.treePrefixPath B n T τ) ≤ |1 / B n| := by
  let : Nonempty (Set.Icc (0 : ℝ) (T : ℝ)) := ⟨⟨0, le_rfl, T.2⟩⟩
  refine (dist_le_iSup_dist _ _).trans ?_
  apply ciSup_le
  intro t
  simpa only [Real.dist_eq] using paperLukasiewiczPath_close_error B n T τ t

/-- Theorem 2 for an arbitrary real-stable norming sequence. -/
theorem theorem2_main {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (hμ : MainAssumptions μ θ)
    (hB : IsNorming μ θ B) {T : ℝ≥0} (hT : 0 < T) :
    Tendsto (fun n => tailWalkHeightLaw μ B n T) atTop (𝓝 (tailExcLaw θ T)) := by
  have herrdist (n : ℕ) (τ : LocallyFinite.Tree) :
      dist (paperLukasiewiczPath B n T τ, TailPair.treeHeightPath B n T τ)
        (TailPair.treePairPath B n T τ) ≤ |1 / B n| := by
    rw [Prod.dist_eq]
    refine max_le (dist_paperLukasiewiczPath_treePrefixPath_le B n T τ) ?_
    change dist (TailPair.treeHeightPath B n T τ) (TailPair.treeHeightPath B n T τ) ≤ _
    rw [dist_self]
    exact abs_nonneg _
  have hBtop : Tendsto B atTop atTop := hB.tendsto_norming_atTop
  have hinv : Tendsto (fun n => |1 / B n|) atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div, abs_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp hBtop).abs
  have herr (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n =>
      (DiscreteForest.tailTreeLaw μ n : Measure LocallyFinite.Tree).real {τ |
        ε < dist (paperLukasiewiczPath B n T τ, TailPair.treeHeightPath B n T τ)
          (TailPair.treePairPath B n T τ)}) atTop (𝓝 0) := by
    have heq : ∀ᶠ n in atTop,
        (DiscreteForest.tailTreeLaw μ n : Measure LocallyFinite.Tree).real {τ |
          ε < dist (paperLukasiewiczPath B n T τ, TailPair.treeHeightPath B n T τ)
            (TailPair.treePairPath B n T τ)} = 0 := by
      filter_upwards [hinv.eventually_lt_const hε] with n hn
      have hs : {τ : LocallyFinite.Tree |
          ε < dist (paperLukasiewiczPath B n T τ, TailPair.treeHeightPath B n T τ)
            (TailPair.treePairPath B n T τ)} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro τ hτ
        exact (not_lt_of_ge (herrdist n τ)) (hn.trans hτ)
      rw [hs]
      simp
    exact tendsto_const_nhds.congr' (heq.mono fun _ hn => hn.symm)
  exact BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability
    (fun n => DiscreteForest.tailTreeLaw μ n)
    (fun n => (measurable_paperLukasiewiczPath B n T).prodMk
      (TailPair.measurable_treeHeightPath B n T))
    (fun n => TailPair.measurable_treePairPath B n T) herr
    (TailPair.tendsto_tailPairLaw_of_attracted hμ.isCritical hμ.one_ne hB hT)

end DuquesneTheorem.Theorem2
