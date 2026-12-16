/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import DuquesneTheorem.Proofs.Theorem3
public import DuquesneTheorem.Proofs.Lemma4
public import DuquesneTheorem.Proofs.Bridge
public import BGW.StableTrees.ExactPlaneTreeLaw
public import BGW.StableTrees.LeafConditioning.Coding.Defs

/-!
# Helpers for `remark2`

The conditioned tree law is transferred to rooted measured GHP convergence through the library's
contour criterion.  Theorem 3 supplies the paper-clock contour limit, and the library's clock
adapter supplies the library-clock limit.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.StableTrees ProbabilityTheory
open scoped NNReal ENNReal

namespace DuquesneTheorem.Remark2

open StableTrees.DiscreteForest StableTrees.ExactContour
open BGW.ContinuumTrees

variable {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}

private theorem toPlaneTree_eq_finiteTreeOrLeaf (τ : LocallyFinite.Tree) :
    toPlaneTree τ = BGW.Looptrees.finiteTreeOrLeaf τ := by
  simp only [toPlaneTree, BGW.Looptrees.finiteTreeOrLeaf]
  rfl

private theorem toPlaneTree_eq_library (τ : LocallyFinite.Tree) :
    toPlaneTree τ = BGW.StableTrees.LeafConditioning.toPlaneTree τ := by
  rfl

private theorem measurable_toPlaneTree_top :
    @Measurable LocallyFinite.Tree PlaneTree _ ⊤ toPlaneTree := by
  change @Measurable LocallyFinite.Tree PlaneTree _ ⊤
    BGW.StableTrees.LeafConditioning.toPlaneTree
  exact @BGW.StableTrees.LeafConditioning.measurable_toPlaneTree

private theorem ae_toPlaneTree_size {n : ℕ} (hn : Admissible μ n) :
    ∀ᵐ τ ∂(exactTreeLaw μ n : Measure LocallyFinite.Tree), (toPlaneTree τ).size = n := by
  filter_upwards [BGW.Looptrees.ae_exactTreeLaw_finite_size hn] with τ hτ
  rw [toPlaneTree_eq_finiteTreeOrLeaf]
  exact hτ.2

private theorem toPlaneTree_toLocallyFinite (t : PlaneTree) :
    toPlaneTree t.toLocallyFinite = t := by
  rw [toPlaneTree_eq_finiteTreeOrLeaf, BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite]

open BGW.Probability.RandomWalk BGW.Probability.RealWalk in
private theorem isStableAttracted_of_isRealStableAttracted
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
        (BGW.Probability.RandomWalk.intWalk (stepLaw μ) n).map
          (fun z : ℤ => (z : ℝ) / B n) := by
      change Measure.map (fun x : ℝ => x / B n)
        (sumLaw (castLaw (stepLaw μ)) n : Measure ℝ) = _
      rw [sumLaw_castLaw, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [hmap]
    simp

open BGW.Probability.RandomWalk in
private theorem exists_stableDomain_norming_ratio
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

private theorem tendsto_norming_div_natCast (hμ : MainAssumptions μ θ) (hB : IsNorming μ θ B) :
    Tendsto (fun n : ℕ => B n / (n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨B', hdom, hnorm⟩ :=
    exists_stableDomain_norming_ratio hμ.isCritical hμ.one_ne hB
  have hh := hnorm.mul (StableTrees.Survival.tendsto_B_div_n hdom)
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hBn := hdom.pos n hn
  field_simp

private theorem tendsto_map_snd_exactHeightContourLaw (hμ : MainAssumptions μ θ)
    (hB : IsNorming μ θ B) :
    Tendsto (fun n => (exactTreeLaw μ n).map (treeContourPath B n 1)) atTop
      (𝓝 ((excLaw θ).map Prod.snd)) := by
  obtain ⟨-, hjoint⟩ := theorem3_of_lemma4 hμ hB
    (fun a ha => Lemma4.lemma4_truncation hμ hB ha)
  have hsnd := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n => exactHeightContourLaw μ B n) ((excLaw θ).map fun p => (p.2, p.2))
    hjoint continuous_snd
  have hlim : (((excLaw θ).map fun p => (p.2, p.2)).map Prod.snd) =
      (excLaw θ).map Prod.snd := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map measurable_snd (measurable_snd.prodMk measurable_snd)
  rw [hlim] at hsnd
  apply hsnd.congr'
  filter_upwards with n
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.map_map measurable_snd (measurable_heightContourPath B n)

/-- Proof of Remark 2. -/
theorem remark2_proof (hμ : MainAssumptions μ θ) (hB : IsNorming μ θ B) :
    Tendsto (fun n => (DiscreteForest.exactTreeLaw μ n).map fun τ =>
        scaledTreeSpace (B n / n) (toPlaneTree τ)) atTop
      (𝓝 (((excLaw θ).map fun p => (p.2 : C(unitInterval, ℝ))).map
        ContinuumTrees.Coding.rootedMeasuredGHSpace)) := by
  obtain ⟨had, -⟩ := theorem3_of_lemma4 hμ hB
    (fun a ha => Lemma4.lemma4_truncation hμ hB ha)
  have htop : Tendsto B atTop atTop := IsRealStableAttracted.tendsto_norming_atTop hB
  have hsmall : Tendsto (fun n : ℕ => B n / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_norming_div_natCast hμ hB
  let b : ℕ → ℝ := fun n =>
    if 0 < B n ∧ 0 < (n : ℝ) then (n : ℝ) / B n else 1
  let P : ℕ → ProbabilityMeasure LocallyFinite.Tree := fun n => exactTreeLaw μ n
  let t : ℕ → LocallyFinite.Tree → PlaneTree := fun _ => toPlaneTree
  have hb (n : ℕ) : 0 < b n := by
    dsimp only [b]
    split_ifs with h
    · exact div_pos h.2 h.1
    · norm_num
  have hb_inv : ∀ᶠ n in atTop, (b n)⁻¹ = B n / (n : ℝ) := by
    filter_upwards [hB.pos, eventually_gt_atTop 0] with n hBn hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp only [b]
    rw [ite_eq_left ⟨hBn, hnR⟩]
    field_simp
  have hbinfty : Tendsto b atTop atTop := by
    have hwithin : Tendsto (fun n : ℕ => B n / (n : ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hsmall, by
        filter_upwards [hB.pos, eventually_gt_atTop 0] with n hBn hn
        exact div_pos hBn (by exact_mod_cast hn)⟩
    have hh := hwithin.inv_tendsto_nhdsGT_zero
    apply hh.congr'
    filter_upwards [hB.pos, eventually_gt_atTop 0] with n hBn hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp only [b, Pi.inv_apply]
    rw [ite_eq_left ⟨hBn, hnR⟩]
    field_simp
  have ht (n : ℕ) : @Measurable LocallyFinite.Tree PlaneTree _ ⊤ (t n) := by
    exact measurable_toPlaneTree_top
  have hratio : ∀ r > 0, Tendsto (fun n => (P n : Measure LocallyFinite.Tree).real
      {τ | r < b n / ((t n τ).size : ℝ)}) atTop (𝓝 0) := by
    intro r hr
    apply tendsto_const_nhds.congr'
    filter_upwards [had, hB.pos, htop.eventually_ge_atTop (1 / r),
      eventually_gt_atTop 0] with n hn hBn hBr hn0
    have hnull : (P n : Measure LocallyFinite.Tree)
        {τ | r < b n / ((t n τ).size : ℝ)} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [ae_toPlaneTree_size hn] with τ hτ
      change ¬r < b n / ((toPlaneTree τ).size : ℝ)
      rw [hτ]
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
      have hbval : b n = (n : ℝ) / B n := by
        dsimp only [b]
        rw [ite_eq_left ⟨hBn, hnR⟩]
      rw [hbval]
      have hclock : ((n : ℝ) / B n) / (n : ℝ) = 1 / B n := by
        field_simp
      rw [hclock]
      apply not_lt_of_ge
      rw [div_le_iff₀ hBn]
      have hh := (div_le_iff₀ hr).mp hBr
      nlinarith
    exact ((measureReal_eq_zero_iff).2 hnull).symm
  have hsize : ∀ R : ℝ, Tendsto (fun n => (P n : Measure LocallyFinite.Tree).real
      {τ | ((t n τ).size : ℝ) < R}) atTop (𝓝 0) :=
    FiniteTree.tendsto_real_size_lt_of_ratio P t b hb hbinfty hratio
  have hP (n : ℕ) : Measurable (fun τ : LocallyFinite.Tree =>
      (b n)⁻¹ • (t n τ).paperContourFunction) :=
    FiniteTree.measurable_paperContour_of_top (Ω := fun _ => LocallyFinite.Tree) (n := n)
      (t n) (b n) (ht n)
  have hG (n : ℕ) : Measurable (fun τ : LocallyFinite.Tree =>
      (b n)⁻¹ • (t n τ).contourFunction) :=
    FiniteTree.measurable_contour_of_top (Ω := fun _ => LocallyFinite.Tree) (n := n)
      (t n) (b n) (ht n)
  have hpaper : Tendsto (fun n => (P n).map
      (fun τ : LocallyFinite.Tree => (b n)⁻¹ • (t n τ).paperContourFunction)) atTop
      (𝓝 ((excLaw θ).map Prod.snd)) := by
    have hclock := tendsto_map_snd_exactHeightContourLaw hμ hB
    apply hclock.congr'
    filter_upwards [had, hb_inv] with n hn hbinv
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.map_congr
    filter_upwards [BGW.Looptrees.ae_exactTreeLaw_finite_size hn] with τ hτ
    obtain ⟨u, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).mpr hτ.1
    rw [BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite] at hτ
    change treeContourPath B n 1 u.toLocallyFinite =
      (b n)⁻¹ • (toPlaneTree u.toLocallyFinite).paperContourFunction
    rw [toPlaneTree_toLocallyFinite]
    apply ContinuousMap.ext
    intro s
    change treeContourPath B n 1 u.toLocallyFinite s =
      (b n)⁻¹ * u.paperContourFunction s
    rw [hbinv]
    exact treeContourPath_eq_paperContourFunction B u hτ.2 s
  have hlim : Tendsto (fun n => (P n).map
      (fun τ : LocallyFinite.Tree => (b n)⁻¹ • (t n τ).contourFunction)) atTop
      (𝓝 ((excLaw θ).map Prod.snd)) :=
    FiniteTree.tendsto_map_contour_of_tendsto_map_paperContour P t b hb hP hG hsize hpaper
  have hF (n : ℕ) : Measurable (fun τ : LocallyFinite.Tree =>
      MetricMeasure.RootedMeasuredGHSpace.scale (b n)⁻¹ (inv_pos.mpr (hb n))
        (MetricMeasure.toRootedMeasuredGHSpace
          (ContinuumTrees.FiniteTree.rootedCompactMeasuredSpace (t n τ)))) :=
    FiniteTree.measurable_rootedMeasuredGHSpace_of_top (Ω := fun _ => LocallyFinite.Tree) (n := n)
      (t n) (hb n) (ht n)
  have hroot := FiniteTree.tendsto_rooted_laws_of_contour P t b hb hbinfty hF hG hratio hlim
  apply hroot.congr'
  filter_upwards [hB.pos, eventually_gt_atTop 0, hb_inv] with n hBn hn hbinv
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.map_congr
  filter_upwards with τ
  change MetricMeasure.RootedMeasuredGHSpace.scale (b n)⁻¹ (inv_pos.mpr (hb n))
      (MetricMeasure.toRootedMeasuredGHSpace
        (ContinuumTrees.FiniteTree.rootedCompactMeasuredSpace (toPlaneTree τ))) =
    scaledTreeSpace (B n / (n : ℝ)) (toPlaneTree τ)
  rw [scaledTreeSpace, dite_eq_left (div_pos hBn hnR)]
  simp only [hbinv]

end DuquesneTheorem.Remark2
