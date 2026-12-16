/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import DuquesneTheorem.Defs
public import DuquesneTheorem.Proofs.Theorem1
public import DuquesneTheorem.Proofs.Lemma2
public import DuquesneTheorem.Proofs.Proposition6
public import DuquesneTheorem.Proofs.Theorem2
public import DuquesneTheorem.Proofs.Lemma3
public import DuquesneTheorem.Proofs.Lemma4
public import DuquesneTheorem.Proofs.Theorem3

/-!
# The main statements

Theorem 1, Lemma 2, Proposition 6, Theorem 2, Lemma 3, Lemma 4 and Theorem 3 of
arXiv:1109.4138v3. Throughout, `θ ∈ (1, 2]`, `μ` satisfies the standing assumptions (i)–(iii)
(`MainAssumptions`), and `B` is a norming sequence (`IsNorming`): the paper fixes one, increasing,
and every statement below holds for each.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.StableTrees ProbabilityTheory
open scoped NNReal ENNReal

namespace DuquesneTheorem

variable {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}

/-- **Theorem 1** (local limit theorem). Let `(Y_n)` be the random walk on `ℤ` started from `0`
with jump law `ν(k) = μ(k + 1)` (so `Y_1` takes values in `ℕ ∪ {-1}`), with `E[Y_1] = 0` (`μ`
critical), `ν` in the domain of attraction of a stable law of index `θ` and `Y_1` non-lattice.
The domain of attraction is taken in the standard sense: `Y_n / b_n → X_1` in distribution for
some sequence `b_n` positive for `n` large (`Y` is centred). This contains the cases listed in
assumption (ii), and also the laws of infinite variance in the Gaussian domain whose tail is not
regularly varying. Then:
(i) there is an increasing sequence of positive reals `(a_n)` with `Y_n / a_n → X_1` in
distribution;
(ii) for every such sequence, `sup_{k ∈ ℤ} |a_n P(Y_n = k) - p_1(k / a_n)| → 0`;
(iii) for every such sequence, `a_n = n^{1/θ} l(n)` for a slowly varying `l`. -/
theorem theorem1 (hθ : 1 < θ ∧ θ ≤ 2) (hc : ∑' k : ℕ, (k : ℝ≥0∞) * μ k = 1)
    (hDA : ∃ b : ℕ → ℝ, IsNorming μ θ b) (hnl : ¬ IsLatticeSet (stepSupport μ)) :
    (∃ a : ℕ → ℝ, Monotone a ∧ (∀ n, 1 ≤ n → 0 < a n) ∧ IsNorming μ θ a) ∧
    (∀ a : ℕ → ℝ, Monotone a → (∀ n, 1 ≤ n → 0 < a n) → IsNorming μ θ a →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k : ℤ,
        |a n * walkProb μ n k - Scalar.stableDensity θ (k / a n)| ≤ ε) ∧
    (∀ a : ℕ → ℝ, Monotone a → (∀ n, 1 ≤ n → 0 < a n) → IsNorming μ θ a →
      ∃ l : ℝ → ℝ, IsSlowlyVarying l ∧ ∀ n : ℕ, 1 ≤ n → a n = (n : ℝ) ^ (1 / θ) * l n) := by
  exact Theorem1.theorem1_main hθ hc hDA hnl

/-- **Lemma 2** (Le Gall & Miermont). Fix `a ∈ (0, 1)`. For every `n ≥ 1` with
`P(ζ_1 = n) > 0` (needed for the conditioning; the paper writes "for every `n ≥ 1`") and every
bounded nonnegative `f` on `ℤ^{⌊an⌋+1}`,
`E[f(W_0, …, W_{⌊an⌋}) | ζ_1 = n]` equals
`E[f(W_0, …, W_{⌊an⌋}) · (φ_{n-⌊an⌋}(W_{⌊an⌋}+1) / φ_n(1)) / (φ*_{n-⌊an⌋}(W_{⌊an⌋}+1) / φ*_n(1)) | ζ_1 ≥ n]`. -/
theorem lemma2 (hμ : MainAssumptions μ θ) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ}
    (hn : 1 ≤ n) (hpos : phi μ n 1 ≠ 0) (f : (Fin (⌊a * n⌋₊ + 1) → ℤ) → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hfb : ∃ C, ∀ x, f x ≤ C) :
    ∫ ω, f (walkPrefix ⌊a * n⌋₊ ω) ∂(jumpSeqLaw μ)[|{ω | hittingTime 1 ω = n}] =
      ∫ ω, f (walkPrefix ⌊a * n⌋₊ ω) *
          ((phi μ (n - ⌊a * n⌋₊) (walk ω ⌊a * n⌋₊ + 1) / phi μ n 1) /
            (phiStar μ (n - ⌊a * n⌋₊) (walk ω ⌊a * n⌋₊ + 1) / phiStar μ n 1))
        ∂(jumpSeqLaw μ)[|{ω | (n : ℕ∞) ≤ hittingTime 1 ω}] := by
  have _hf0 := hf0
  have _hfb := hfb
  simpa only [lemma2Ratio, walkPrefix] using lemma2_main hμ ha hn hpos f

/-- **Proposition 6.** For `a ∈ (0, 1)` and `x > 0`, let
`Γ_a(x) = θ q_{1-a}(x) / ∫_{1-a}^∞ q_s(x) ds` (`gammaA θ a x`). For every bounded measurable
`G ≥ 0` of `((X_t)_{0 ≤ t ≤ a}, (H_t)_{0 ≤ t ≤ a})`,
`N(G · Γ_a(X_a) | ζ > 1) = N(G | ζ = 1)`.
The paper takes `G` on `D([0,a], ℝ²)`; here `G` is on `D([0,a], ℝ) × C([0,a], ℝ)`, which covers
it since `H` is continuous. -/
theorem proposition6 (hθ : 1 < θ ∧ θ ≤ 2) {a : ℝ≥0} (ha : a ∈ Set.Ioo (0 : ℝ≥0) 1)
    (G : Skorokhod.D (a : ℝ) ℝ × C(Set.Icc (0 : ℝ) a, ℝ) → ℝ) (hG : Measurable G)
    (hG0 : ∀ z, 0 ≤ G z) (hGb : ∃ C, ∀ z, G z ≤ C) :
    ∫ z, G (restrictPair (T := 1) ha.2.le z) *
        gammaA θ a (evalEnd a (restrictPair (T := 1) ha.2.le z).1) ∂(tailExcLaw θ 1) =
      ∫ z : Skorokhod.D 1 ℝ × C(Set.Icc (0 : ℝ) 1, ℝ), G (restrictPair (T := 1) ha.2.le z)
        ∂(excLaw θ : Measure (Skorokhod.D 1 ℝ × C(Set.Icc (0 : ℝ) 1, ℝ))) := by
  obtain ⟨C, hC⟩ := hGb
  exact ((gamma_identity hθ a ha G hG
    ⟨C, fun z => by rw [abs_of_nonneg (hG0 z)]; exact hC z⟩).2.2).symm

/-- **Theorem 2** (Duquesne & Le Gall). Let `t_n` have law `P_μ(· | ζ ≥ n)`. Then
`((W_{⌊nt⌋}(t_n) / B_n, (B_n/n) H_{nt}(t_n)))_{0 ≤ t ≤ T}` converges in distribution to
`(X_t, H_t)_{0 ≤ t ≤ T}` under `N(· | ζ > 1)`, for every `T > 0` (the paper displays `t ≥ 0`
on the left and `0 ≤ t ≤ 1` on the right; `T = 1` is its displayed range). -/
theorem theorem2 (hμ : MainAssumptions μ θ) (hB : IsNorming μ θ B) {T : ℝ≥0} (hT : 0 < T) :
    Tendsto (fun n => tailWalkHeightLaw μ B n T) atTop (𝓝 (tailExcLaw θ T)) := by
  exact Theorem2.theorem2_main hμ hB hT

/-- **Lemma 3.** Fix `α > 0`. (i) `sup_{1 ≤ k ≤ α B_n} |n φ_n(k) - q_1(k / B_n)| → 0`;
(ii) `sup_{1 ≤ k ≤ α B_n} |φ*_n(k) - ∫_1^∞ q_s(k / B_n) ds| → 0`. -/
theorem lemma3 (hμ : MainAssumptions μ θ) (hB : IsNorming μ θ B) {α : ℝ} (hα : 0 < α) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ α * B n →
      |n * phi μ n k - qKernel θ 1 (k / B n)| ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ α * B n →
      |phiStar μ n k - sizeTailKernel θ 1 (k / B n)| ≤ ε) := by
  constructor
  · intro ε hε
    exact lemma3_local_uniform hμ hB hα hε
  · intro ε hε
    exact lemma3_tail_uniform hμ hB hα hε

/-- **Lemma 4.** Fix `a ∈ (0, 1)` and let `t_n` have law `P_μ(· | ζ = n)`. Then
`((B_n/n) H_{nt}(t_n))_{0 ≤ t ≤ a}` converges in distribution in `C([0,a], ℝ)` to
`(H_t)_{0 ≤ t ≤ a}` under `N(· | ζ = 1)`. (`P_μ(ζ = n) > 0` for `n` large, by aperiodicity.) -/
theorem lemma4 (hμ : MainAssumptions μ θ) (hB : IsNorming μ θ B) {a : ℝ≥0}
    (ha : a ∈ Set.Ioo (0 : ℝ≥0) 1) :
    Tendsto (fun n => exactHeightLaw μ B n a) atTop (𝓝 (excHeightPrefixLaw θ a ha.2.le)) := by
  exact Lemma4.lemma4_truncation hμ hB ha

/-- **Theorem 3** (Duquesne). Let `t_n` have law `P_μ(· | ζ = n)`, which is defined for `n`
large by aperiodicity. Then
`((B_n/n) H_{nt}(t_n), (B_n/n) C_{2nt}(t_n))_{0 ≤ t ≤ 1}` converges in distribution to
`(H_t, H_t)_{0 ≤ t ≤ 1}` under `N(· | ζ = 1)`. -/
theorem theorem3 (hμ : MainAssumptions μ θ) (hB : IsNorming μ θ B) :
    (∀ᶠ n in atTop, Admissible μ n) ∧
      Tendsto (fun n => exactHeightContourLaw μ B n) atTop
        (𝓝 ((excLaw θ).map fun p => (p.2, p.2))) := by
  exact theorem3_of_lemma4 hμ hB fun a ha => Lemma4.lemma4_truncation hμ hB ha

end DuquesneTheorem
