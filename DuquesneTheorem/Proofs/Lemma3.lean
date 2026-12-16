/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import DuquesneTheorem.Proofs.Bridge
public import DuquesneTheorem.Proofs.Proposition2

/-!
# Helpers for `lemma3`

The canonical integer hitting times are identified with the library's forest weights. The
library's uniform local and tail limits are then transferred from a stable-domain norming to an
arbitrary norming sequence, using convergence of types and Lipschitz estimates for the kernels.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory BGW BGW.StableTrees
open scoped NNReal ENNReal BigOperators Topology

namespace DuquesneTheorem

private def lemma3IntToReal (ω : ℕ → ℤ) : ℕ → ℝ := fun i => (ω i : ℝ)

private lemma lemma3_measurable_intToReal : Measurable lemma3IntToReal := by
  unfold lemma3IntToReal
  fun_prop

private lemma lemma3_measurable_walk (k : ℕ) : Measurable (fun ω : ℕ → ℤ => walk ω k) := by
  unfold walk
  fun_prop

private lemma lemma3_map_intToReal (μ : PMF ℕ) :
    (jumpSeqLaw μ).map lemma3IntToReal =
      (Probability.RealWalk.iidLaw (realOffspringStepLaw μ) : Measure (ℕ → ℝ)) := by
  change (Measure.infinitePi fun _ : ℕ => stepLaw μ).map
      (fun ω i => ((ω i : ℤ) : ℝ)) =
    Measure.infinitePi fun _ : ℕ => (stepLaw μ).map (fun z : ℤ => (z : ℝ))
  exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => stepLaw μ) (fun _ => by fun_prop)

private lemma lemma3_map_prefix (μ : PMF ℕ) (n : ℕ) :
    (jumpSeqLaw μ).map (fun (ω : ℕ → ℤ) (i : Fin n) => ω i) =
      Measure.pi (fun _ : Fin n => stepLaw μ) :=
  (Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective).trans
    (Measure.infinitePi_eq_pi _)

private lemma lemma3_walk_measureReal (μ : PMF ℕ) (n : ℕ) (z : ℤ) :
    (jumpSeqLaw μ).real {ω | walk ω n = z} = walkProb μ n z := by
  have hmap : (jumpSeqLaw μ).map (fun ω => walk ω n) = walkLaw μ n := by
    rw [← Attraction.intWalk_stepLaw]
    rw [← Probability.RandomWalk.map_sum_pi_eq_intWalk, ← lemma3_map_prefix]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext ω
    exact (Fin.sum_univ_eq_sum_range (fun i => ω i) n).symm
  have hprob : walkProb μ (n : ℤ) z = (walkLaw μ n).real {z} := by
    simp [walkProb]
  rw [hprob, ← hmap, map_measureReal_apply (lemma3_measurable_walk n)
    (measurableSet_singleton _)]
  rfl

private lemma lemma3_hittingTime_eq_nat_iff (j : ℤ) (ω : ℕ → ℤ) (n : ℕ) :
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

private lemma lemma3_walkHitTime_eq_nat_iff (j n : ℕ) (w : ℕ → ℝ) :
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

private lemma lemma3_walk_succ (ω : ℕ → ℤ) (k : ℕ) :
    walk ω (k + 1) = walk ω k + ω k := by
  simp [walk, Finset.sum_range_succ]

private lemma lemma3_exists_eq_of_walk_le {j : ℕ} (hj : 1 ≤ j) (ω : ℕ → ℤ)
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
          have hnext := lemma3_walk_succ ω q
          have hstep := hsteps q
          omega
        obtain ⟨k, hkn, hk⟩ := ih hprev
        exact ⟨k, hkn.trans (Nat.le_succ q), hk⟩

private lemma lemma3_partialSum_intToReal (ω : ℕ → ℤ) (k : ℕ) :
    Probability.RealWalk.partialSum (lemma3IntToReal ω) k = (walk ω k : ℝ) := by
  simp [Probability.RealWalk.partialSum, lemma3IntToReal, walk]

private lemma lemma3_walkHitTime_intToReal {j : ℕ} (hj : 1 ≤ j) (ω : ℕ → ℤ)
    (hsteps : ∀ i, -1 ≤ ω i) (n : ℕ) :
    walkHitTime j (lemma3IntToReal ω) = (n : ℕ∞) ↔ hittingTime j ω = (n : ℕ∞) := by
  rw [lemma3_walkHitTime_eq_nat_iff, lemma3_hittingTime_eq_nat_iff]
  constructor
  · rintro ⟨hn, hbefore⟩
    rw [lemma3_partialSum_intToReal] at hn
    have hn' : walk ω n ≤ -(j : ℤ) := by exact_mod_cast hn
    obtain ⟨k, hkn, hk⟩ := lemma3_exists_eq_of_walk_le hj ω hsteps hn'
    have hkeq : k = n := by
      by_contra hne
      have hlt : k < n := Nat.lt_of_le_of_ne hkn hne
      have hreal := hbefore k hlt
      rw [lemma3_partialSum_intToReal, hk] at hreal
      norm_cast at hreal
      exact lt_irrefl _ hreal
    subst k
    refine ⟨hk, fun q hqn hq => ?_⟩
    have hreal := hbefore q hqn
    rw [lemma3_partialSum_intToReal, hq] at hreal
    norm_cast at hreal
    exact lt_irrefl _ hreal
  · rintro ⟨hn, hbefore⟩
    have hnreal : Probability.RealWalk.partialSum (lemma3IntToReal ω) n ≤ -(j : ℝ) := by
      rw [lemma3_partialSum_intToReal, hn]
      norm_cast
    refine ⟨hnreal, fun k hkn => ?_⟩
    rw [lemma3_partialSum_intToReal]
    by_contra hk
    have hk' : walk ω k ≤ -(j : ℤ) := by exact_mod_cast le_of_not_gt hk
    obtain ⟨q, hqk, hq⟩ := lemma3_exists_eq_of_walk_le hj ω hsteps hk'
    exact hbefore q (hqk.trans_lt hkn) hq

private lemma lemma3_ae_steps (μ : PMF ℕ) :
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

private lemma lemma3_hitting_measure (μ : PMF ℕ) {j n : ℕ} (hj : 1 ≤ j) :
    (jumpSeqLaw μ) {ω | hittingTime (j : ℤ) ω = (n : ℕ∞)} = forestWeight μ j n := by
  have hmass : (Probability.RealWalk.iidLaw (realOffspringStepLaw μ) : Measure (ℕ → ℝ))
      {w | walkHitTime j w = (n : ℕ∞)} = forestWeight μ j n :=
    walkHitTime_mass_eq_forestWeight μ hj n
  rw [← lemma3_map_intToReal μ] at hmass
  have hset : MeasurableSet {w : ℕ → ℝ | walkHitTime j w = (n : ℕ∞)} :=
    (measurable_walkHitTime j) (measurableSet_singleton _)
  rw [← hmass, Measure.map_apply lemma3_measurable_intToReal hset]
  apply measure_congr
  filter_upwards [lemma3_ae_steps μ] with ω hω
  exact propext (lemma3_walkHitTime_intToReal hj ω hω n).symm

private lemma lemma3_phi_eq_forestMass (μ : PMF ℕ) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    phi μ n k = forestMass μ k n := by
  rw [proposition2_aux μ hk hn, lemma3_walk_measureReal, forestMass,
    Scalar.forestWeight_toReal_eq μ hk hn]

private lemma lemma3_ae_hittingTime_ne_top {μ : PMF ℕ} {θ : ℝ} {a : ℕ → ℝ}
    (ha : StableDomain μ θ a) {j : ℕ} (hj : 1 ≤ j) :
    ∀ᵐ ω ∂(jumpSeqLaw μ), hittingTime (j : ℤ) ω ≠ ⊤ := by
  have hreal := ae_walkHitTime_ne_top ha j
  have hset : MeasurableSet {w : ℕ → ℝ | walkHitTime j w ≠ ⊤} :=
    (measurableSet_eq_fun (measurable_walkHitTime j) measurable_const).compl
  rw [← lemma3_map_intToReal μ, ae_map_iff lemma3_measurable_intToReal.aemeasurable hset] at hreal
  filter_upwards [hreal, lemma3_ae_steps μ] with ω hω hsteps
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hω
  have heq := (lemma3_walkHitTime_intToReal hj ω hsteps n).mp hn.symm
  rw [heq]
  exact ENat.natCast_ne_top n

private lemma lemma3_measurable_hittingTime (j : ℤ) : Measurable (hittingTime j) := by
  apply ENat.measurable_iff.mpr
  intro n
  have heq : hittingTime j ⁻¹' {(n : ℕ∞)} =
      {ω | walk ω n = -j} ∩ ⋂ k : Fin n, {ω | walk ω k ≠ -j} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter]
    rw [lemma3_hittingTime_eq_nat_iff]
    constructor
    · rintro ⟨hn, hbefore⟩
      exact ⟨hn, fun k => hbefore k k.isLt⟩
    · rintro ⟨hn, hbefore⟩
      exact ⟨hn, fun k hk => hbefore ⟨k, hk⟩⟩
  rw [heq]
  exact (measurableSet_eq_fun (lemma3_measurable_walk n) measurable_const).inter
    (MeasurableSet.iInter fun k =>
      (measurableSet_eq_fun (lemma3_measurable_walk k) measurable_const).compl)

private lemma lemma3_phiStar_eq_forestTail {μ : PMF ℕ} {θ : ℝ} {a : ℕ → ℝ}
    (ha : StableDomain μ θ a) {n k : ℕ} (hk : 1 ≤ k) :
    phiStar μ n k = forestTail μ k n := by
  let _ : IsProbabilityMeasure (jumpSeqLaw μ) := by
    unfold jumpSeqLaw
    infer_instance
  let E : ℕ → Set (ℕ → ℤ) := fun p =>
    if n ≤ p then {ω | hittingTime (k : ℤ) ω = (p : ℕ∞)} else ∅
  have hmeas : ∀ p, MeasurableSet (E p) := by
    intro p
    dsimp only [E]
    split_ifs
    · exact measurableSet_eq_fun (lemma3_measurable_hittingTime (k : ℤ)) measurable_const
    · exact MeasurableSet.empty
  have hdis : Pairwise (Function.onFun Disjoint E) := by
    intro p q hpq
    dsimp only [E, Function.onFun]
    split_ifs <;> try simp
    apply Set.disjoint_left.2
    intro ω hp hq
    exact hpq (ENat.natCast_inj.1 (hp.symm.trans hq))
  have heq : {ω : ℕ → ℤ | (n : ℕ∞) ≤ hittingTime (k : ℤ) ω} =ᵐ[jumpSeqLaw μ] ⋃ p, E p := by
    filter_upwards [lemma3_ae_hittingTime_ne_top ha hk] with ω hω
    apply propext
    have hcoe := ENat.natCast_toNat hω
    constructor
    · intro hn
      have hnp : n ≤ (hittingTime (k : ℤ) ω).toNat := by
        rw [← ENat.natCast_le_natCast, hcoe]
        exact hn
      exact Set.mem_iUnion.2 ⟨(hittingTime (k : ℤ) ω).toNat, by
        dsimp only [E]
        rw [ite_eq_left hnp]
        exact hcoe.symm⟩
    · intro hmem
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hmem
      by_cases hnp : n ≤ p
      · dsimp only [E] at hp
        rw [ite_eq_left hnp] at hp
        rw [hp]
        exact_mod_cast hnp
      · simp [E, hnp] at hp
  rw [phiStar, measureReal_def, measure_congr heq, measure_iUnion hdis hmeas,
    ENNReal.tsum_toReal_eq (fun _ => measure_ne_top (jumpSeqLaw μ) _)]
  unfold forestTail
  apply tsum_congr
  intro p
  by_cases hnp : n ≤ p
  · rw [Set.indicator_of_mem (show p ∈ Ici n from hnp)]
    change ((jumpSeqLaw μ) (E p)).toReal = (forestWeight μ k p).toReal
    dsimp only [E]
    rw [ite_eq_left hnp, lemma3_hitting_measure μ hk]
  · simp [E, hnp]

/-- Convergence of types transfers a uniform approximation between norming sequences when the
limit kernel is Lipschitz on the relevant bounded interval. -/
private lemma lemma3_change_norming {μ : PMF ℕ} {θ : ℝ} {B a : ℕ → ℝ}
    (hB : IsNorming μ θ B) (ha : StableDomain μ θ a) {α : ℝ} (hα : 0 < α)
    (F : ℕ → ℕ → ℝ) (K : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y : ℝ, 0 ≤ x → x ≤ 2 * α → 0 ≤ y → y ≤ 2 * α →
      |K x - K y| ≤ L * |x - y|)
    (hbase : ∀ {η : ℝ}, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ≤ (2 * α) * a n → |F n k - K ((k : ℝ) / a n)| ≤ η)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ α * B n →
      |F n k - K ((k : ℝ) / B n)| ≤ ε := by
  have hr : Tendsto (fun n => B n / a n) atTop (𝓝 1) := hB.tendsto_norming_ratio ha
  let δ : ℝ := min 1 (ε / (2 * (L * α + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hrδ : ∀ᶠ n : ℕ in atTop, |B n / a n - 1| < δ := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hr δ hδ
    filter_upwards [eventually_ge_atTop N] with n hn
    simpa only [Real.dist_eq] using hN n hn
  filter_upwards [hbase (half_pos hε), hrδ, hB.pos, eventually_ge_atTop 1]
    with n hn hrn hBn0 hn1
  intro k hk hkα
  have hBn : 0 < B n := hBn0
  have han : 0 < a n := ha.pos n hn1
  have hrpos : 0 < B n / a n := div_pos hBn han
  have hrlt : B n / a n < 2 := by
    have habs := hrn.trans_le (min_le_left _ _)
    rw [abs_lt] at habs
    linarith
  have hx0 : 0 ≤ (k : ℝ) / B n := div_nonneg (Nat.cast_nonneg _) hBn.le
  have hxα : (k : ℝ) / B n ≤ α := (div_le_iff₀ hBn).mpr hkα
  have hxy : (k : ℝ) / a n = ((k : ℝ) / B n) * (B n / a n) := by
    field_simp
  have hy0 : 0 ≤ (k : ℝ) / a n := div_nonneg (Nat.cast_nonneg _) han.le
  have hyα : (k : ℝ) / a n ≤ 2 * α := by
    rw [hxy]
    calc
      ((k : ℝ) / B n) * (B n / a n) ≤ α * (B n / a n) :=
        mul_le_mul_of_nonneg_right hxα hrpos.le
      _ ≤ α * 2 := mul_le_mul_of_nonneg_left hrlt.le hα.le
      _ = 2 * α := by ring
  have hka : (k : ℝ) ≤ (2 * α) * a n := (div_le_iff₀ han).mp hyα
  have hker : |K ((k : ℝ) / a n) - K ((k : ℝ) / B n)| ≤
      L * α * |B n / a n - 1| := by
    calc
      |K ((k : ℝ) / a n) - K ((k : ℝ) / B n)| ≤
          L * |(k : ℝ) / a n - (k : ℝ) / B n| :=
        hLip _ _ hy0 hyα hx0 (hxα.trans (by linarith))
      _ = L * ((k : ℝ) / B n) * |B n / a n - 1| := by
        rw [hxy, show (k : ℝ) / B n * (B n / a n) - (k : ℝ) / B n =
          (k : ℝ) / B n * (B n / a n - 1) by ring, abs_mul, abs_of_nonneg hx0]
        ring
      _ ≤ L * α * |B n / a n - 1| := by
        have habs : 0 ≤ |B n / a n - 1| := abs_nonneg _
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hxα hL) habs
  have hδle : δ ≤ ε / (2 * (L * α + 1)) := min_le_right _ _
  have hsmall : L * α * |B n / a n - 1| ≤ ε / 2 := by
    have hLa : 0 ≤ L * α := mul_nonneg hL hα.le
    calc
      L * α * |B n / a n - 1| ≤ L * α * δ := mul_le_mul_of_nonneg_left hrn.le hLa
      _ ≤ L * α * (ε / (2 * (L * α + 1))) := mul_le_mul_of_nonneg_left hδle hLa
      _ = (L * α * ε) / (2 * (L * α + 1)) := by ring
      _ ≤ ε / 2 := by
        rw [div_le_iff₀ (by positivity : 0 < 2 * (L * α + 1))]
        nlinarith
  calc
    |F n k - K ((k : ℝ) / B n)| =
        |(F n k - K ((k : ℝ) / a n)) +
          (K ((k : ℝ) / a n) - K ((k : ℝ) / B n))| := by congr 1; ring
    _ ≤ |F n k - K ((k : ℝ) / a n)| + |K ((k : ℝ) / a n) - K ((k : ℝ) / B n)| :=
      abs_add_le _ _
    _ ≤ ε / 2 + L * α * |B n / a n - 1| := add_le_add (hn k hk hka) hker
    _ ≤ ε := by linarith

/-- The first uniform estimate of Lemma 3. -/
theorem lemma3_local_uniform {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hμ : MainAssumptions μ θ) (hB : IsNorming μ θ B) {α : ℝ} (hα : 0 < α)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ α * B n →
      |n * phi μ n k - qKernel θ 1 (k / B n)| ≤ ε := by
  obtain ⟨a, ha⟩ := hμ.exists_stableDomain
  have hspan : Scalar.latticeSpan μ = 1 :=
    (Attraction.aperiodic_iff_latticeSpan_eq_one hμ.isCritical hμ.one_ne).mp hμ.aperiodic
  obtain ⟨L, hL, hLip⟩ := qKernel_one_lipschitzOn hμ.theta_mem (2 * α)
  refine lemma3_change_norming hB ha hα (fun n k => (n : ℝ) * phi μ n k)
    (qKernel θ 1) hL hLip (ε := ε) ?_ hε
  intro η hη
  filter_upwards [forestLocalLimit_uniform ha (a := 1) (b := 1) (M := 2 * α)
    zero_lt_one le_rfl (by positivity) hη, eventually_ge_atTop 1] with n hn hn1
  intro k hk hka
  rw [lemma3_phi_eq_forestMass μ hn1 hk]
  have han : 0 < a n := ha.pos n hn1
  have hdiv : ((Scalar.latticeSpan μ : ℤ)) ∣ ((n : ℤ) - (k : ℤ)) := by
    rw [hspan]
    simp
  have hest := hn n k (by simp) (by simp) ((div_le_iff₀ han).mpr hka) hdiv
  rw [hspan] at hest
  have hcast : ((n : ℝ) / (n : ℝ)) = 1 := div_self (by exact_mod_cast (show n ≠ 0 by omega))
  rw [hcast] at hest
  simpa only [one_mul, Nat.cast_one, Int.cast_one] using hest

/-- The second uniform estimate of Lemma 3. -/
theorem lemma3_tail_uniform {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hμ : MainAssumptions μ θ) (hB : IsNorming μ θ B) {α : ℝ} (hα : 0 < α)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ α * B n →
      |phiStar μ n k - sizeTailKernel θ 1 (k / B n)| ≤ ε := by
  obtain ⟨a, ha⟩ := hμ.exists_stableDomain
  obtain ⟨L, hL, hLip⟩ := sizeTailKernel_lipschitz hμ.theta_mem
  refine lemma3_change_norming hB ha hα (fun n k => phiStar μ n k)
    (sizeTailKernel θ 1) hL (fun x y hx hxa hy _ => hLip x y hx hy) (ε := ε) ?_ hε
  intro η hη
  filter_upwards [forestTailLimit_uniform_fullRange ha (α := 2 * α) (by positivity)
    hη] with n hn
  intro k hk hka
  rw [lemma3_phiStar_eq_forestTail ha hk]
  exact hn k hk hka

end DuquesneTheorem
