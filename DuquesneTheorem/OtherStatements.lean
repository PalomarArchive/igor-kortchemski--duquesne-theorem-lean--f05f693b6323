/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import DuquesneTheorem.Defs
public import DuquesneTheorem.Proofs.Definition2
public import DuquesneTheorem.Proofs.Proposition1
public import DuquesneTheorem.Proofs.Proposition2
public import DuquesneTheorem.Proofs.Proposition3
public import DuquesneTheorem.Proofs.Proposition4
public import DuquesneTheorem.Proofs.Proposition5
public import DuquesneTheorem.Proofs.Lemma1
public import DuquesneTheorem.Proofs.Remark1
public import DuquesneTheorem.Proofs.Remark2
public import DuquesneTheorem.Proofs.Remark3
public import DuquesneTheorem.Proofs.Witness

/-!
# The other numbered results

Definition 2 (its existence and uniqueness claim), Propositions 1–5, Lemma 1 and Remarks 1–3 of
arXiv:1109.4138v3. Definitions 1, 3 and 4 are encodings (`LocallyFinite.Tree` and
`PlaneTree`, the codings of `DuquesneTheorem.Defs`, `IsLatticeSet`); they assert nothing.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.StableTrees ProbabilityTheory
open scoped NNReal ENNReal

namespace DuquesneTheorem

variable {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}

/-- **Definition 2** (existence and uniqueness of `P_ρ`). Let `ρ` be a probability measure on
`ℕ` with mean at most `1` and `ρ(1) < 1`. The Galton–Watson law `bienaymeLaw ρ` has the branching
property (the root has `j` children with probability `ρ(j)`, and given that it has `j` children
with `ρ(j) > 0`, the `j` subtrees are i.i.d. with the same law), it is the only probability
measure with this property, and it is carried by finite trees. -/
theorem definition2 (ρ : PMF ℕ) (hm : ∑' k : ℕ, (k : ℝ≥0∞) * ρ k ≤ 1) (h1 : ρ 1 < 1) :
    LocallyFinite.IsBienayme (LocallyFinite.bienaymeLaw ρ.toMeasure) ρ.toMeasure ∧
      (∀ P : Measure LocallyFinite.Tree, IsProbabilityMeasure P →
        LocallyFinite.IsBienayme P ρ.toMeasure → P = LocallyFinite.bienaymeLaw ρ.toMeasure) ∧
      ∀ᵐ τ ∂(LocallyFinite.bienaymeLaw ρ.toMeasure), LocallyFinite.FiniteVertices τ := by
  refine ⟨(LocallyFinite.exists_unique_bienaymeLaw _).1,
    (LocallyFinite.exists_unique_bienaymeLaw _).2, ?_⟩
  apply LocallyFinite.ae_finiteVertices_bienaymeLaw
  · rw [lintegral_countable']
    simpa only [PMF.toMeasure_apply_singleton ρ _ (measurableSet_singleton _)] using hm
  · rw [PMF.toMeasure_apply_singleton ρ _ (measurableSet_singleton _)]
    exact h1.ne

/-- **Proposition 1.** `(W_0, W_1, …, W_{ζ_1})` has the same law as the Łukasiewicz path
`(W_0(τ), …, W_{ζ(τ)}(τ))` of a `GW_μ` tree `τ`; in particular `ζ(τ)` has the law of `ζ_1`.
The laws are compared on each finite list of integers and on each value of `ζ`. -/
theorem proposition1 (hμ : MainAssumptions μ θ) :
    (∀ l : List ℤ, (jumpSeqLaw μ).real {ω | hittingTime 1 ω ≠ ⊤ ∧ walkUntilHit ω = l} =
        (LocallyFinite.bienaymeLaw μ.toMeasure).real
          {τ | LocallyFinite.FiniteVertices τ ∧ DiscreteForest.treeLukasiewiczPath τ = l}) ∧
      ∀ n : ℕ, (jumpSeqLaw μ).real {ω | hittingTime 1 ω = n} =
        (LocallyFinite.bienaymeLaw μ.toMeasure).real (LocallyFinite.sizeEvent n) := by
  exact proposition1_proof hμ

/-- **Proposition 2** (Kemperman's formula). For all integers `1 ≤ j ≤ n`,
`P(ζ_j = n) = (j / n) P(W_n = -j)`. -/
theorem proposition2 (hμ : MainAssumptions μ θ) {j n : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    phi μ n j = j / n * (jumpSeqLaw μ).real {ω | walk ω n = -(j : ℤ)} := by
  have _hμ := hμ
  exact proposition2_aux μ hj (hj.trans hjn)

/-- **Proposition 3** (Potter bounds). Fix `ε > 0` and a slowly varying `L`. There are `C > 1`
and `N` with `C⁻¹ x^{-ε} ≤ L(nx)/L(n) ≤ C x^ε` for every integer `n ≥ N` and every `x ≥ 1`. -/
theorem proposition3 {ε : ℝ} (hε : 0 < ε) {L : ℝ → ℝ} (hL : IsSlowlyVarying L) :
    ∃ C : ℝ, 1 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x : ℝ, 1 ≤ x →
      C⁻¹ * x ^ (-ε) ≤ L (n * x) / L n ∧ L (n * x) / L n ≤ C * x ^ ε := by
  obtain ⟨C, hC, N, hN⟩ := BGW.Analysis.RegularVariation.SlowVariation.slow_potter_nat hL.1
    (fun x hx => hL.2.1 x hx.le) hL.2.2.2 hε
  exact ⟨C, hC, N, fun n hn x hx => by simpa only [one_div] using hN n hn x hx⟩

/-- **Remark 1.** Under the standing assumptions, the jump law `ν` of `W` is non-lattice. -/
theorem remark1 (hμ : MainAssumptions μ θ) : ¬ IsLatticeSet (stepSupport μ) := by
  exact remark1_nonLattice_stepSupport hμ

/-- **Lemma 1.** For a norming sequence `B_n = n^{1/θ} h(n)`:
(i) `P_μ(ζ(τ) = n) ∼ p_1(0) / (n B_n)`; (ii) `P_μ(ζ(τ) ≥ n) ∼ θ p_1(0) / B_n`. -/
theorem lemma1 (hμ : MainAssumptions μ θ) (hB : IsNorming μ θ B) :
    Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (LocallyFinite.bienaymeLaw μ.toMeasure).real (LocallyFinite.sizeEvent n))
        (fun n : ℕ => Scalar.stableDensity θ 0 / (n * B n)) ∧
      Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (LocallyFinite.bienaymeLaw μ.toMeasure).real (Attraction.sizeGeEvent n))
        (fun n : ℕ => θ * Scalar.stableDensity θ 0 / B n) := by
  exact lemma1_asymptotics hμ hB

/-- **Proposition 4** (Markov property under `N( · | ζ > t)`). Fix `t > 0`. On `{ζ > t}`, given
`(X_s)_{0 ≤ s ≤ t}`, the future `(X_{t+s})_{s ≥ 0}` has the law of the stable process started from
`X_t` and stopped upon hitting `0`: for nonnegative measurable `F` of the past and `G` of the
future, `N(1_{ζ>t} F G) = N(1_{ζ>t} F K_{X_t} G)`. -/
theorem proposition4 (hθ : 1 < θ ∧ θ ≤ 2) (t : ℝ≥0) (ht : 0 < t)
    (F : Skorokhod.D (t : ℝ) ℝ → ℝ≥0∞) (hF : Measurable F)
    (G : Skorokhod.DLoc → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ e in {e : Excursion | t < e.lifetime},
        F (excursionRestrict t e) * G (futureFrom t e) ∂(excursionMeasure θ)) =
      ∫⁻ e in {e : Excursion | t < e.lifetime},
        F (excursionRestrict t e) *
          (∫⁻ f, G f ∂(killedStableKernel θ (e.valueNN t))) ∂(excursionMeasure θ) := by
  exact excursion_markov_lintegral hθ t ht F hF G hG

/-- **Proposition 5.** For `x > 0`, the first passage time `T(x) = inf{t ≥ 0 : X_t < -x}` has
density `q_t(x) = (x/t) p_t(-x)` on `t > 0`. The equality of laws also says that
`T(x) < ∞` almost surely. -/
theorem proposition5 (hθ : 1 < θ ∧ θ ≤ 2) (x : ℝ≥0) (hx : 0 < x) :
    passageLaw θ x = volume.withDensity
      (fun s => ENNReal.ofReal (if 0 < s then qKernel θ s x else 0)) := by
  exact passageLaw_eq_qKernel hθ x hx

/-- **Remark 2.** The tree `t_n` of law `P_μ(· | ζ = n)`, with its graph distance multiplied by
`B_n / n`, converges in distribution to the `θ`-stable tree, the tree coded by `(H_t)_{0≤t≤1}`
under `N( · | ζ = 1)`. Stated for the rooted measured Gromov–Hausdorff–Prokhorov topology (uniform
measure on the vertices), which is stronger than the paper's Gromov–Hausdorff convergence. The junk values (no scaling when
`B_n ≤ 0`, a one-vertex tree when `n` is not admissible) concern finitely many `n` only. -/
theorem remark2 (hμ : MainAssumptions μ θ) (hB : IsNorming μ θ B) :
    Tendsto (fun n => (DiscreteForest.exactTreeLaw μ n).map fun τ =>
        scaledTreeSpace (B n / n) (toPlaneTree τ)) atTop
      (𝓝 (((excLaw θ).map fun p => (p.2 : C(unitInterval, ℝ))).map
        ContinuumTrees.Coding.rootedMeasuredGHSpace)) := by
  exact Remark2.remark2_proof hμ hB

/-- **Remark 3.** Let `μ` be supercritical (mean `> 1`, possibly infinite), with `μ(0) > 0` and
aperiodic. There is a critical `μ'` in the exponential family of `μ`, `μ'(k) = c s^k μ(k)` with
`s ∈ (0, 1)`, that satisfies the standing assumptions with `θ = 2` and gives the same conditioned
trees: `P_{μ'}(· | ζ = n) = P_μ(· | ζ = n)` for every `n`. Consequently Theorem 3 holds for `μ`,
with `θ = 2` and a norming sequence of `μ'`. -/
theorem remark3 (hsup : 1 < ∑' k : ℕ, (k : ℝ≥0∞) * μ k) (h0 : μ 0 ≠ 0)
    (hap : AddSubgroup.closure (((↑) : ℕ → ℤ) '' {j : ℕ | μ j ≠ 0}) = ⊤) :
    ∃ μ' : PMF ℕ, (∃ s : ℝ≥0, 0 < s ∧ s < 1 ∧ ∃ c : ℝ≥0∞, ∀ k, μ' k = c * (s : ℝ≥0∞) ^ k * μ k) ∧
      MainAssumptions μ' 2 ∧
      (∀ n, DiscreteForest.exactTreeLaw μ' n = DiscreteForest.exactTreeLaw μ n) ∧
      ∃ B : ℕ → ℝ, IsNorming μ' 2 B ∧ (∀ᶠ n in atTop, Admissible μ n) ∧
        Tendsto (fun n => exactHeightContourLaw μ B n) atTop
          (𝓝 ((excLaw 2).map fun p => (p.2, p.2))) := by
  exact remark3_of_theorem3 (fun ν B hν hB =>
    theorem3_of_lemma4 hν hB fun a ha => Lemma4.lemma4_truncation hν hB ha) hsup h0 hap

/-- **Sanity check** (not a result of the paper): the standing assumptions (i)–(iii) are
satisfiable, by the geometric law `μ(k) = 2^{-(k+1)}` (critical, variance `2`, aperiodic) with
`θ = 2`. -/
theorem mainAssumptions_witness :
    ∃ μ : PMF ℕ, (∀ k, μ k = (1 / 2 : ℝ≥0∞) ^ (k + 1)) ∧ MainAssumptions μ 2 := by
  exact ⟨Witness.geometricPMF, Witness.geometricPMF_apply, Witness.geometricPMF_mainAssumptions⟩

end DuquesneTheorem
