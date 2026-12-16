/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW

/-!
# Paper-facing definitions

Definitions for *A simple proof of Duquesne's theorem on contour processes of conditioned
Galton-Watson trees* (arXiv:1109.4138v3), cited by the paper's numbers.

The objects of the paper are those of random-trees-lean (`BGW`):

* the Galton–Watson law `P_μ` (Definition 2) is `BGW.LocallyFinite.bienaymeLaw`, on locally finite
  plane trees; `P_μ(· | ζ = n)` is `BGW.StableTrees.DiscreteForest.exactTreeLaw μ n` and
  `P_μ(· | ζ ≥ n)` is `BGW.StableTrees.DiscreteForest.tailTreeLaw μ n`;
* the height function `H_t(τ)` and the contour function `C_t(τ)` (Definition 3), interpolated, with
  `H_k(τ) = 0` for `k ≥ ζ(τ)` and `C_t(τ) = 0` for `t ≥ 2(ζ(τ) - 1)`, are
  `BGW.StableTrees.TailPair.treeHeightLin` and `BGW.StableTrees.ExactContour.treeContourLin`;
  the rescaled paths `(B_n/n · H_{nt})` and `(B_n/n · C_{2nt})` are `treeHeightPath` and
  `treeContourPath`;
* the spectrally positive stable process `X` with `E[exp(-λ X_t)] = exp(t λ^θ)`, the density `p_1`
  of `X_1` (`BGW.StableTrees.Scalar.stableDensity θ`), `q_s(x) = (x/s) p_s(-x)` (`qKernel θ s x`),
  `∫_r^∞ q_s(x) ds` (`sizeTailKernel θ r x`) and `Γ_a` (`gammaA θ a`);
* the law of `(X_t, H_t)_{0 ≤ t ≤ T}` under `N(· | ζ > 1)` is `tailExcLaw θ T`, and under
  `N(· | ζ = 1)` (the normalized excursion with its height process) is `excLaw θ`, on
  `D([0,T], ℝ) × C([0,T], ℝ)`.

This file adds the paper's standing assumptions, its Łukasiewicz path (with `W_k = 0` for
`k > ζ`), the random walk `W` with jump law `ν(k) = μ(k + 1)` and its hitting times `ζ_j`.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.StableTrees
open scoped NNReal ENNReal

namespace DuquesneTheorem

/-- A slowly varying function in the sense of the paper (assumption (ii) and Proposition 3): a
measurable `L : ℝ → ℝ`, nonnegative on `[0, ∞)` (the paper's `ℝ₊ → ℝ₊`), with `L(x) > 0` for `x`
large enough and `L(t x) / L(x) → 1` as `x → ∞` for every `t > 0`. Measurability is not written
in assumption (ii); the paper requires it where slow variation is used (Proposition 3), and it is
part of the standard definition (Bingham–Goldie–Teugels). -/
def IsSlowlyVarying (L : ℝ → ℝ) : Prop :=
  Measurable L ∧ (∀ x, 0 ≤ x → 0 ≤ L x) ∧ (∀ᶠ x in atTop, 0 < L x) ∧
    ∀ t : ℝ, 0 < t → Tendsto (fun x => L (t * x) / L x) atTop (𝓝 1)

/-- The variance `∑_k (k - 1)^2 μ(k)` of a critical offspring distribution (in `[0, ∞]`). -/
noncomputable def offspringVariance (μ : PMF ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) - 1) ^ 2) * μ k

/-- Assumption (ii): `μ` is in the domain of attraction of a stable law of index `θ`, in one of
the two forms the paper lists: either the variance of `μ` is positive and finite (then `θ = 2`:
this is the only index for which a law of finite variance is in the domain of attraction), or
`μ([j, ∞)) = j^{-θ} L(j)` for every integer `j ≥ 1`, with `L` slowly varying. -/
def InDomainOfAttraction (μ : PMF ℕ) (θ : ℝ) : Prop :=
  (θ = 2 ∧ 0 < offspringVariance μ ∧ offspringVariance μ < ∞) ∨
    ∃ L : ℝ → ℝ, IsSlowlyVarying L ∧
      ∀ j : ℕ, 1 ≤ j → (μ.toMeasure (Set.Ici j)).toReal = (j : ℝ) ^ (-θ) * L j

/-- Definition 4: a set `A ⊆ ℤ` is lattice if `A ⊆ b + dℤ` for some `b ∈ ℤ` and some integer
`d ≥ 2`. -/
def IsLatticeSet (A : Set ℤ) : Prop :=
  ∃ b : ℤ, ∃ d : ℕ, 2 ≤ d ∧ ∀ z ∈ A, (d : ℤ) ∣ z - b

/-- The support `{k ≥ -1 : ν(k) ≠ 0}` of the jump law `ν(k) = μ(k + 1)`. -/
def stepSupport (μ : PMF ℕ) : Set ℤ := {z | ∃ j : ℕ, μ j ≠ 0 ∧ z = (j : ℤ) - 1}

/-- The paper's standing assumptions (i)–(iii) on the offspring distribution `μ`, for a fixed
`θ ∈ (1, 2]`: (i) `μ` is critical, `∑ k μ(k) = 1`; (ii) `μ` is in the domain of attraction of a
stable law of index `θ`; (iii) `μ` is aperiodic: the additive subgroup of `ℤ` spanned by
`{j : μ(j) ≠ 0}` is `ℤ`. -/
structure MainAssumptions (μ : PMF ℕ) (θ : ℝ) : Prop where
  theta_mem : 1 < θ ∧ θ ≤ 2
  critical : ∑' k : ℕ, (k : ℝ≥0∞) * μ k = 1
  domain : InDomainOfAttraction μ θ
  aperiodic : AddSubgroup.closure (((↑) : ℕ → ℤ) '' {j : ℕ | μ j ≠ 0}) = ⊤

/-- `B` is a norming sequence: `B_n > 0` for `n` large and `W_n / B_n → X_1` in distribution,
where `W_n = U_1 + ⋯ + U_n - n` with `U_i` i.i.d. of law `μ` and `E[exp(-λ X_1)] = exp(λ^θ)`
(random-trees-lean's `IsRealStableAttracted` for the jump law `ν(k) = μ(k + 1)`). The paper fixes
one such sequence, increasing (after Theorem 1); its statements hold for every one. -/
def IsNorming (μ : PMF ℕ) (θ : ℝ) (B : ℕ → ℝ) : Prop :=
  IsRealStableAttracted (realOffspringStepLaw μ) θ B

/-- The increments of the paper's Łukasiewicz path of a tree `τ` (Definition 3):
`k_{u(i)}(τ) - 1` for `i < ζ(τ)`, then `+1` at `i = ζ(τ)` (so that `W_k = 0` for `k > ζ(τ)`, the
paper's convention), then `0`. For an infinite tree (a null event for a critical `μ`), the
library's list of increments is empty. -/
noncomputable def paperIncrementSeq (τ : LocallyFinite.Tree) : ℕ → ℝ := fun i =>
  if i < (PathTail.treeIncrements τ).length then ((PathTail.treeIncrements τ).getD i 0 : ℤ)
  else if i = (PathTail.treeIncrements τ).length then 1 else 0

/-- The rescaled Łukasiewicz path `(W_{⌊nt⌋}(τ) / B_n)_{0 ≤ t ≤ T}`, in `D([0,T], ℝ)`, with the
paper's convention `W_k(τ) = 0` for `k > ζ(τ)`. -/
noncomputable def paperLukasiewiczPath (B : ℕ → ℝ) (n : ℕ) (T : ℝ≥0) (τ : LocallyFinite.Tree) :
    Skorokhod.D (T : ℝ) ℝ :=
  Skorokhod.realStepPath T n (B n) (paperIncrementSeq τ)

/-- The law of `((W_{⌊nt⌋}(t_n) / B_n, (B_n/n) H_{nt}(t_n)))_{0 ≤ t ≤ T}` for `t_n` of law
`P_μ(· | ζ ≥ n)`. -/
noncomputable def tailWalkHeightLaw (μ : PMF ℕ) (B : ℕ → ℝ) (n : ℕ) (T : ℝ≥0) :
    ProbabilityMeasure (Skorokhod.D (T : ℝ) ℝ × C(Set.Icc (0 : ℝ) T, ℝ)) :=
  (DiscreteForest.tailTreeLaw μ n).map fun τ =>
    (paperLukasiewiczPath B n T τ, TailPair.treeHeightPath B n T τ)

/-- The law of `((B_n/n) H_{nt}(t_n))_{0 ≤ t ≤ a}` for `t_n` of law `P_μ(· | ζ = n)`. -/
noncomputable def exactHeightLaw (μ : PMF ℕ) (B : ℕ → ℝ) (n : ℕ) (a : ℝ≥0) :
    ProbabilityMeasure C(Set.Icc (0 : ℝ) a, ℝ) :=
  (DiscreteForest.exactTreeLaw μ n).map (TailPair.treeHeightPath B n a)

/-- The law of `((B_n/n) H_{nt}(t_n), (B_n/n) C_{2nt}(t_n))_{0 ≤ t ≤ 1}` for `t_n` of law
`P_μ(· | ζ = n)`. -/
noncomputable def exactHeightContourLaw (μ : PMF ℕ) (B : ℕ → ℝ) (n : ℕ) :
    ProbabilityMeasure (C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ)) :=
  (DiscreteForest.exactTreeLaw μ n).map (ExactContour.heightContourPath B n)

/-- The law of `(H_t)_{0 ≤ t ≤ a}` under `N(· | ζ = 1)`. -/
noncomputable def excHeightPrefixLaw (θ : ℝ) (a : ℝ≥0) (ha : a ≤ 1) :
    ProbabilityMeasure C(Set.Icc (0 : ℝ) a, ℝ) :=
  (excLaw θ).map fun p => (restrictPair (T := 1) ha p).2

/-! ### The random walk `W` with jump law `ν(k) = μ(k + 1)` -/

/-- The law of the i.i.d. sequence of jumps of `W`, each of law `ν(k) = μ(k + 1)`, `k ≥ -1`. -/
noncomputable def jumpSeqLaw (μ : PMF ℕ) : Measure (ℕ → ℤ) :=
  Measure.infinitePi fun _ : ℕ => stepLaw μ

/-- `W_k = ω_0 + ⋯ + ω_{k-1}`. -/
def walk (ω : ℕ → ℤ) (k : ℕ) : ℤ := ∑ i ∈ Finset.range k, ω i

/-- `ζ_j = inf{n ≥ 0 : W_n = -j}`, in `ℕ∞` (`⊤` if `W` never hits `-j`). -/
noncomputable def hittingTime (j : ℤ) (ω : ℕ → ℤ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : walk ω n = -j), (n : ℕ∞)

/-- `φ_p(j) = P(ζ_j = p)`. -/
noncomputable def phi (μ : PMF ℕ) (p : ℕ) (j : ℤ) : ℝ :=
  (jumpSeqLaw μ).real {ω | hittingTime j ω = p}

/-- `φ*_p(j) = P(ζ_j ≥ p)`. -/
noncomputable def phiStar (μ : PMF ℕ) (p : ℕ) (j : ℤ) : ℝ :=
  (jumpSeqLaw μ).real {ω | (p : ℕ∞) ≤ hittingTime j ω}

/-- `(W_0, …, W_m)`. -/
def walkPrefix (m : ℕ) (ω : ℕ → ℤ) : Fin (m + 1) → ℤ := fun i => walk ω i

/-- The path `(W_0, W_1, …, W_{ζ_1})` of the walk stopped at its first hit of `-1`, as a list;
the empty list when `W` never hits `-1` (a null event for a critical `μ`). -/
noncomputable def walkUntilHit (ω : ℕ → ℤ) : List ℤ :=
  if hittingTime 1 ω = ⊤ then [] else
    (List.range ((hittingTime 1 ω).toNat + 1)).map (walk ω)

/-! ### Trees as metric spaces (Remark 2) -/

open Classical in
/-- The finite plane tree of a finite `τ`; the one-vertex tree when `τ` is infinite (a null event
for a critical `μ`). -/
noncomputable def toPlaneTree (τ : LocallyFinite.Tree) : PlaneTree :=
  if h : LocallyFinite.FiniteVertices τ then PlaneTree.equivFiniteVertices.symm ⟨τ, h⟩
  else PlaneTree.node []

/-- The finite tree `t`, with its graph distance multiplied by `c`, its uniform measure on
vertices and its root, as a rooted measured isometry class; unscaled when `c ≤ 0` (a junk value
used only for finitely many `n`). -/
noncomputable def scaledTreeSpace (c : ℝ) (t : PlaneTree) : MetricMeasure.RootedMeasuredGHSpace :=
  if hc : 0 < c then
    MetricMeasure.RootedMeasuredGHSpace.scale c hc
      (MetricMeasure.toRootedMeasuredGHSpace (ContinuumTrees.FiniteTree.rootedCompactMeasuredSpace t))
  else MetricMeasure.toRootedMeasuredGHSpace (ContinuumTrees.FiniteTree.rootedCompactMeasuredSpace t)

end DuquesneTheorem
