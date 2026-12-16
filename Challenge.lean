/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib

/-!
# A simple proof of Duquesne's theorem on contour processes of conditioned Galton–Watson trees

arXiv:1109.4138v3: Theorems 1–3, Lemmas 1–4, Propositions 1–6, Remarks 1 and 3, Definition 2, and a
satisfiability check of the standing assumptions. Remark 2 (the metric-space consequence, proved in the development
as rooted measured GHP convergence) is not included, for the 1,000-line limit. `MainAssumptions μ θ` is the paper's
(i)–(iii). Deviations: every norming `B` (`IsNorming`: positive eventually, `W_n/B_n → X_1`), not only the paper's
increasing one; Theorem 1 takes the standard domain-of-attraction hypothesis; finite variance forces `θ = 2`; Theorem 2
for every horizon `T > 0`; Lemma 2 assumes `P(ζ_1 = n) > 0`; Proposition 6 on `D[0,a] × C[0,a]`; Remark 3 adds
`μ(0) > 0`, aperiodicity and `θ = 2` for the tilt. The objects are restated from
random-trees-lean (`BGW`) and the project (`DuquesneTheorem`) under their own names, so that
Comparator checks each statement and every definition it reaches against the development.
Auxiliary lemmas reached through definitions (`X._proof_N`, proof fields, `IsProbabilityMeasure`
facts) are construction holes, proved in Solution. Solution never imports Challenge.
-/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option linter.auxLemma false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Set Topology Complex
open scoped ENNReal NNReal Topology Classical

-- These spellings preserve the development's instance paths, without changing values.
local infix:50 " ≤ᵣ " => @LE.le ℝ (@Preorder.toLE ℝ Real.instPreorder)
local infix:50 " <ᵣ " => @LT.lt ℝ (@Preorder.toLT ℝ (@PartialOrder.toPreorder ℝ Real.partialOrder))
macro "twoReal[" h:term "]" : term =>
  `(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast $h))
local notation "zeroRField" => @OfNat.ofNat ℝ (nat_lit 0) (@Zero.toOfNat0 ℝ
  Real.instField.toSemifield.toDivisionSemiring.toGroupWithZero.toMonoidWithZero.toMulZeroOneClass.toMulZeroClass.toZero)
local notation "zeroRSemiring" => @OfNat.ofNat ℝ (nat_lit 0) (@Zero.toOfNat0 ℝ
  (@MulZeroClass.toZero ℝ (@instMulZeroClassOfSemiring ℝ Real.semiring)))
local notation "invRField" => @Inv.inv ℝ Real.instField.toSemifield.toDivisionSemiring.toGroupWithZero.toDivisionMonoid.toDivInvOneMonoid.toInvOneClass.toInv
local notation "mulRSemiring" => @HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@MulZeroClass.toMul ℝ (@instMulZeroClassOfSemiring ℝ Real.semiring)))
local notation "coeNNSemiring" => @Subtype.val ℝ (fun x => @LE.le ℝ (@Preorder.toLE ℝ (@PartialOrder.toPreorder ℝ Real.partialOrder)) zeroRSemiring x)
syntax "forallRealAE[" term "]" ident " in " term ", " term : term
macro_rules
  | `(forallRealAE[$h] $s:ident in $m, $p) =>
    `(@Filter.Eventually ℝ (fun $s : ℝ => $p)
      (@MeasureTheory.ae ℝ (@MeasureTheory.Measure ℝ (@MeasureTheory.MeasureSpace.toMeasurableSpace ℝ Real.measureSpace))
        (@MeasureTheory.Measure.instFunLike ℝ (@MeasureTheory.MeasureSpace.toMeasurableSpace ℝ Real.measureSpace)) $h $m))
local notation "unitHorizons" => (fun n => @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))
/-! ## Stable laws and the offspring walk -/
theorem BGW.StableTrees.Scalar.stableDensity._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
open BGW BGW.StableTrees
/-- The characteristic function `θ ↦ exp((-iθ)^α)` of the limit law (principal power). -/
noncomputable def BGW.StableTrees.Scalar.stableCF (α : ℝ) (θ : ℝ) : ℂ := cexp ((-((↑θ : ℂ) * I)) ^ (↑α : ℂ))
/-- The density `p_1 = d_α` of the limit law, defined by Fourier inversion of `exp((-iθ)^α)`. -/
noncomputable def BGW.StableTrees.Scalar.stableDensity (α : ℝ) (x : ℝ) : ℝ :=
  (1 : ℝ) / (twoReal[BGW.StableTrees.Scalar.stableDensity._proof_1] * Real.pi) * (∫ (θ : ℝ), Scalar.stableCF α θ * cexp (-((↑θ : ℂ) * (↑x : ℂ) * I))).re
/-- The law of one increment `X = K - 1`. -/
noncomputable def BGW.StableTrees.stepLaw (μ : PMF ℕ) : Measure ℤ := Measure.map (fun (k : ℕ) => (↑k : ℤ) - (1 : ℤ)) μ.toMeasure
/-- The law of the sum of `n` independent increments; the empty sum is zero. -/
noncomputable def BGW.StableTrees.walkLaw (μ : PMF ℕ) : ℕ → Measure ℤ
  | 0 => Measure.dirac 0
  | m + 1 => (BGW.StableTrees.walkLaw μ m).conv (stepLaw μ)
/-- A walk point probability `P(W_m = i)`, extended to zero at negative integer times. -/
noncomputable def BGW.StableTrees.walkProb (μ : PMF ℕ) (m : ℤ) (i : ℤ) : ℝ := if 0 ≤ m then (walkLaw μ m.toNat).real {i} else 0
theorem BGW.Probability.RealWalk.iidLaw._proof_1 : ∀ (ν : ProbabilityMeasure ℝ), IsProbabilityMeasure (Measure.infinitePi fun (x : ℕ) => (↑ν : Measure ℝ)) := by sorry
open BGW.Probability.RealWalk
/-- The canonical real iid law `ν ^ ⊗ ℕ` on sequences. -/
noncomputable def BGW.Probability.RealWalk.iidLaw (ν : ProbabilityMeasure ℝ) : ProbabilityMeasure (ℕ → ℝ) :=
  (⟨Measure.infinitePi fun (x : ℕ) => (↑ν : Measure ℝ), iidLaw._proof_1 ν⟩ :
    { μ : Measure (ℕ → ℝ) // IsProbabilityMeasure μ })
/-- The partial sum `ω 0 + ⋯ + ω (m-1)`. -/
noncomputable def BGW.Probability.RealWalk.partialSum (ω : ℕ → ℝ) (m : ℕ) : ℝ := ∑ i ∈ Finset.range m, ω i
/-- The law of the sum of `m` iid steps. -/
noncomputable def BGW.Probability.RealWalk.sumLaw (ν : ProbabilityMeasure ℝ) (m : ℕ) : ProbabilityMeasure ℝ :=
  (iidLaw ν).map fun (ω : ℕ → ℝ) => partialSum ω m
/-- The law of the sum of `m` iid steps divided by `B m`. -/
noncomputable def BGW.Probability.RealWalk.scaledSumLaw (ν : ProbabilityMeasure ℝ) (B : ℕ → ℝ) (m : ℕ) : ProbabilityMeasure ℝ :=
  (sumLaw ν m).map fun (x : ℝ) => x / B m
theorem BGW.StableTrees.stableLaw._proof_2 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
theorem BGW.StableTrees.stableLaw._proof_1 : ∀ (θ : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) θ) (@LE.le Real
  Real.instLE θ (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat
  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat
  (nat_lit 0)))))))) → @IsProbabilityMeasure Real Real.measurableSpace (@Measure.withDensity Real (@MeasureSpace.toMeasurableSpace
  Real Real.measureSpace) (@volume Real Real.measureSpace) fun x => ENNReal.ofReal (Scalar.stableDensity θ x)) := by sorry
theorem BGW.StableTrees.stableLaw._proof_3 : IsProbabilityMeasure (Measure.dirac (0 : ℝ)) := by sorry
/-- The spectrally positive θ-stable law, `E[exp(-λ X)] = exp(λ^θ)`, for `1 < θ ≤ 2`; junk `δ₀` outside this range. -/
noncomputable def BGW.StableTrees.stableLaw (θ : ℝ) : ProbabilityMeasure ℝ :=
  if hθ : (1 : ℝ) < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableLaw._proof_2] then
    (⟨volume.withDensity fun (x : ℝ) => ENNReal.ofReal (Scalar.stableDensity θ x), stableLaw._proof_1 θ hθ⟩ :
      { μ : Measure ℝ // IsProbabilityMeasure μ })
  else (⟨Measure.dirac (0 : ℝ), stableLaw._proof_3⟩ : { μ : Measure ℝ // IsProbabilityMeasure μ })
namespace BGW.StableTrees
/-- Real scalar attraction: `B n > 0` only eventually; no monotonicity, no centering, and no moment assumption. -/
structure IsRealStableAttracted (ν : ProbabilityMeasure ℝ) (θ : ℝ) (B : ℕ → ℝ) : Prop where
  index_mem : 1 < θ ∧ θ ≤ 2
  pos : ∀ᶠ n in atTop, 0 < B n
  converges : Tendsto (fun n => scaledSumLaw ν B n) atTop (𝓝 (stableLaw θ))
end BGW.StableTrees
theorem BGW.StableTrees.castLaw._proof_1 : ∀ (ν : Measure ℤ) [IsProbabilityMeasure ν], IsProbabilityMeasure (Measure.map (fun (z : ℤ) => (↑z : ℝ)) ν) := by sorry
/-- The cast pushforward of an integer step law to `ℝ`. -/
noncomputable def BGW.StableTrees.castLaw (ν : Measure ℤ) [arg_inst_0 : IsProbabilityMeasure ν] : ProbabilityMeasure ℝ :=
  (⟨Measure.map (fun (z : ℤ) => (↑z : ℝ)) ν, castLaw._proof_1 ν⟩ : { μ : Measure ℝ // IsProbabilityMeasure μ })
theorem BGW.StableTrees.Attraction.isProbabilityMeasure_stepLaw : ∀ (μ : PMF ℕ), IsProbabilityMeasure (stepLaw μ) := by sorry
attribute [instance] BGW.StableTrees.Attraction.isProbabilityMeasure_stepLaw
/-- The real offspring step law `K - 1`, as a cast of `stepLaw μ`. -/
noncomputable def BGW.StableTrees.realOffspringStepLaw (μ : PMF ℕ) : ProbabilityMeasure ℝ := castLaw (stepLaw μ)
/-- The density of the stable law at time `t > 0`: `t^{-1/θ} p₁(t^{-1/θ} x)`. -/
noncomputable def BGW.StableTrees.stableDensityAt (θ t x : ℝ) : ℝ := t ^ (-1 / θ) * Scalar.stableDensity θ (t ^ (-1 / θ) * x)
/-- The Kendall density `q_s(x) = (x/s) p_s(-x)`. -/
noncomputable def BGW.StableTrees.qKernel (θ s x : ℝ) : ℝ := (x / s) * stableDensityAt θ s (-x)
/-- The size-tail kernel `∫_{s > r} q_s(x) ds`. -/
noncomputable def BGW.StableTrees.sizeTailKernel (θ r x : ℝ) : ℝ := ∫ s in Ioi r, qKernel θ s x
/-- The Gamma factor `Γ_a(x) = θ q_{1-a}(x) / ∫_{1-a}^∞ q_s(x) ds`. -/
noncomputable def BGW.StableTrees.gammaA (θ a x : ℝ) : ℝ := θ * qKernel θ (1 - a) x / sizeTailKernel θ (1 - a) x
/-! ## The standing assumptions -/
namespace DuquesneTheorem
/-- Slow variation: `L` measurable, `≥ 0` on `[0, ∞)`, eventually `> 0`, `L(t x) / L(x) → 1` for every `t > 0`. -/
def IsSlowlyVarying (L : ℝ → ℝ) : Prop :=
  Measurable L ∧ (∀ x, 0 ≤ x → 0 ≤ L x) ∧ (∀ᶠ x in atTop, 0 < L x) ∧
    ∀ t : ℝ, 0 < t → Tendsto (fun x => L (t * x) / L x) atTop (𝓝 1)
/-- The variance `∑_k (k - 1)^2 μ(k)` of a critical offspring distribution (in `[0, ∞]`). -/
noncomputable def offspringVariance (μ : PMF ℕ) : ℝ≥0∞ := ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) - 1) ^ 2) * μ k
theorem InDomainOfAttraction._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- Assumption (ii): either `θ = 2` and the variance of `μ` is positive and finite, or
`μ([j, ∞)) = j^{-θ} L(j)` for every integer `j ≥ 1`, with `L` slowly varying. -/
def InDomainOfAttraction (μ : PMF ℕ) (θ : ℝ) : Prop :=
  (θ = twoReal[DuquesneTheorem.InDomainOfAttraction._proof_1] ∧ 0 < offspringVariance μ ∧ offspringVariance μ < ∞) ∨
    ∃ L : ℝ → ℝ, IsSlowlyVarying L ∧ ∀ j : ℕ, 1 ≤ j → (μ.toMeasure (Set.Ici j)).toReal = (j : ℝ) ^ (-θ) * L j
/-- Definition 4: `A ⊆ ℤ` is lattice if `A ⊆ b + dℤ` for some `b ∈ ℤ` and some integer `d ≥ 2`. -/
def IsLatticeSet (A : Set ℤ) : Prop := ∃ b : ℤ, ∃ d : ℕ, 2 ≤ d ∧ ∀ z ∈ A, (d : ℤ) ∣ z - b
/-- The support `{k ≥ -1 : ν(k) ≠ 0}` of the jump law `ν(k) = μ(k + 1)`. -/
def stepSupport (μ : PMF ℕ) : Set ℤ := {z | ∃ j : ℕ, μ j ≠ 0 ∧ z = (j : ℤ) - 1}
/-- The standing assumptions: `θ ∈ (1, 2]`, (i) `μ` critical, (ii) `InDomainOfAttraction μ θ`, (iii) `μ` aperiodic.
Every result below except Theorem 1 takes this bundle. -/
structure MainAssumptions (μ : PMF ℕ) (θ : ℝ) : Prop where
  theta_mem : 1 < θ ∧ θ ≤ 2
  critical : ∑' k : ℕ, (k : ℝ≥0∞) * μ k = 1
  domain : InDomainOfAttraction μ θ
  aperiodic : AddSubgroup.closure (((↑) : ℕ → ℤ) '' {j : ℕ | μ j ≠ 0}) = ⊤
/-- `B` is a norming sequence: `B_n > 0` for `n` large and `W_n / B_n → X_1` in distribution, `W_n` the sum of `n`
i.i.d. steps of law `ν(k) = μ(k + 1)`, `E[exp(-λ X_1)] = exp(λ^θ)`. -/
def IsNorming (μ : PMF ℕ) (θ : ℝ) (B : ℕ → ℝ) : Prop := IsRealStableAttracted (realOffspringStepLaw μ) θ B
end DuquesneTheorem
/-! ## Plane trees and the Galton–Watson law -/
/-- A vertex address, with positive child indices and `[]` for the root. -/
noncomputable abbrev BGW.LocallyFinite.Address : Type := List ℕ
open BGW.LocallyFinite
/-- A field assigning a finite offspring count to each address. -/
noncomputable abbrev BGW.LocallyFinite.Offspring : Type := Address → ℕ
/-- Invalid children have zero offspring; the condition propagates to descendants. -/
noncomputable def BGW.LocallyFinite.Canonical (f : Offspring) : Prop :=
  ∀ (u : Address) (j : ℕ), ¬((1 : ℕ) ≤ j ∧ j ≤ f u) → f (u ++ [j]) = (0 : ℕ)
/-- Canonical offspring fields describe possibly infinite, locally finite plane trees. -/
noncomputable abbrev BGW.LocallyFinite.Tree : Type := { f : Offspring // Canonical f }
-- `bootstrap.genMatcherCode false` only gives `pruneRaw` its own matcher, as in the development (no value change).
set_option bootstrap.genMatcherCode false in
/-- Keep the offspring count at an address only if each step is a valid child of the retained counts above it. -/
noncomputable def BGW.LocallyFinite.pruneRaw (f : Offspring) : Address → ℕ
  | [] => f []
  | j :: u => if 1 ≤ j ∧ j ≤ f [] then BGW.LocallyFinite.pruneRaw (fun v => f (j :: v)) u else 0
theorem BGW.LocallyFinite.canonical_pruneRaw : ∀ (f : Offspring), Canonical (pruneRaw f) := by sorry
/-- The tree obtained from an offspring field by discarding the counts at absent addresses. -/
noncomputable def BGW.LocallyFinite.prune (f : Offspring) : LocallyFinite.Tree :=
  (⟨pruneRaw f, canonical_pruneRaw f⟩ : { f : Offspring // Canonical f })
/-- Independent μ-distributed potential offspring at every address; μ is a probability measure. -/
noncomputable def BGW.LocallyFinite.offspringFieldLaw (μ : Measure ℕ) [arg_inst_0 : IsProbabilityMeasure μ] : Measure Offspring :=
  Measure.infinitePi fun (x : Address) => μ
/-- The Bienaymé–Galton–Watson law `P_μ` with offspring law `μ`. -/
noncomputable def BGW.LocallyFinite.bienaymeLaw (μ : Measure ℕ) [arg_inst_0 : IsProbabilityMeasure μ] : Measure LocallyFinite.Tree :=
  Measure.map prune (offspringFieldLaw μ)
/-- The number of children of the root. -/
noncomputable def BGW.LocallyFinite.degree (T : LocallyFinite.Tree) : ℕ := (↑T : Offspring) []
theorem BGW.LocallyFinite.child._proof_1 : ∀ (T : LocallyFinite.Tree) (j : Nat) (u : Address) (k : Nat), Not (And (@LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1)
  (instOfNatNat (nat_lit 1))) k) (@LE.le Nat instLENat k (@Subtype.val Offspring (fun f => Canonical f) T (@List.cons Nat j u)))) →
  @Eq Nat (@Subtype.val Offspring (fun f => Canonical f) T (@HAppend.hAppend Address (List Nat) Address (@instHAppendOfAppend
  Address (@List.instAppend Nat)) (@List.cons Nat j u) (@List.cons Nat k (@List.nil Nat)))) (@OfNat.ofNat Nat (nat_lit 0)
  (instOfNatNat (nat_lit 0))) := by sorry
/-- Re-root at child `j`. An absent child is represented by `leaf`. -/
noncomputable def BGW.LocallyFinite.child (T : LocallyFinite.Tree) (j : ℕ) : LocallyFinite.Tree :=
  (⟨fun (u : Address) => (↑T : Offspring) (j :: u), child._proof_1 T j⟩ : { f : Offspring // Canonical f })
/-- Membership of an address, including leaves and the root. -/
noncomputable def BGW.LocallyFinite.Present (T : BGW.LocallyFinite.Tree) : Address → Prop
  | [] => True
  | j :: u => 1 ≤ j ∧ j ≤ degree T ∧ BGW.LocallyFinite.Present (child T j) u
/-- Finiteness refers to the vertices, not to the support of the offspring field. -/
noncomputable def BGW.LocallyFinite.FiniteVertices (T : LocallyFinite.Tree) : Prop := {u : Address | Present T u}.Finite
theorem BGW.LocallyFinite.leaf._proof_1 : ∀ (x : Address) (x : ℕ), ¬((1 : ℕ) ≤ x ∧ x ≤ (0 : ℕ)) → (0 : ℕ) = (0 : ℕ) := by sorry
/-- The tree consisting only of its root. -/
noncomputable def BGW.LocallyFinite.leaf : LocallyFinite.Tree :=
  (⟨fun (x : Address) => (0 : ℕ), leaf._proof_1⟩ : { f : Offspring // Canonical f })
/-- Finite rooted ordered trees, with no vertex labels. -/
noncomputable def BGW.PlaneTree : Type := WType fun (n : ℕ) => Fin n
/-- A tree is determined by the ordered list of subtrees attached to its root. -/
noncomputable def BGW.PlaneTree.equivChildren : PlaneTree ≃ List PlaneTree :=
  (WType.equivSigma fun (n : ℕ) => Fin n).trans List.equivSigmaTuple.symm
/-- The ordered subtrees attached to the root. -/
noncomputable def BGW.PlaneTree.children (t : PlaneTree) : List PlaneTree := (PlaneTree.equivChildren : PlaneTree → List PlaneTree) t
/-- The number of children of the root. -/
noncomputable def BGW.PlaneTree.rootDegree (t : PlaneTree) : ℕ := t.children.length
/-- Offspring count at a positive-index address; invalid addresses have count zero. -/
noncomputable def BGW.PlaneTree.offspringAt : PlaneTree → List ℕ → ℕ
  | t, [] => t.rootDegree
  | _, 0 :: _ => 0
  | t, (i + 1) :: u => ((t.children[i]?).map (fun s => BGW.PlaneTree.offspringAt s u)).getD 0
theorem BGW.PlaneTree.canonical_offspringAt : ∀ (t : PlaneTree), Canonical t.offspringAt := by sorry
/-- View a finite plane tree as a canonical locally finite tree. -/
noncomputable def BGW.PlaneTree.toLocallyFinite (t : PlaneTree) : LocallyFinite.Tree :=
  (⟨t.offspringAt, PlaneTree.canonical_offspringAt t⟩ : { f : Offspring // Canonical f })
/-- Bottom-up recursion: `fold g` applies `g` to the values already computed at the children of the root. -/
noncomputable def BGW.PlaneTree.fold {β : Type*} (g : List β → β) : PlaneTree → β := WType.elim β fun ⟨_, f⟩ => g (List.ofFn f)
/-- Outdegrees in root-first depth-first order. -/
noncomputable def BGW.PlaneTree.degrees : PlaneTree → List ℕ := PlaneTree.fold fun (ds : List (List ℕ)) => ds.length :: ds.flatten
/-- Integer Łukasiewicz increments; subtraction is not truncated at zero. -/
noncomputable def BGW.PlaneTree.increments (t : PlaneTree) : List ℤ := List.map (fun (d : ℕ) => (↑d : ℤ) - (1 : ℤ)) t.degrees
theorem BGW.PlaneTree.finiteVertices_toLocallyFinite : ∀ (t : PlaneTree), FiniteVertices t.toLocallyFinite := by sorry
theorem BGW.PlaneTree.equivFiniteVertices._proof_2 :
    (Function.Injective fun (t : PlaneTree) => (⟨t.toLocallyFinite, finiteVertices_toLocallyFinite t⟩ : { T : Tree // FiniteVertices T })) ∧
    Function.Surjective fun (t : PlaneTree) => (⟨t.toLocallyFinite, finiteVertices_toLocallyFinite t⟩ : { T : Tree // FiniteVertices T }) := by sorry
/-- The finite-tree type is equivalent to the finite part of the locally finite carrier. -/
noncomputable def BGW.PlaneTree.equivFiniteVertices : PlaneTree ≃ { T : LocallyFinite.Tree // FiniteVertices T } :=
  Equiv.ofBijective (fun t => ⟨t.toLocallyFinite, finiteVertices_toLocallyFinite t⟩) equivFiniteVertices._proof_2
/-- The tree is finite and has exactly `n` vertices (`ζ = n`). -/
noncomputable def BGW.LocallyFinite.sizeEvent (n : ℕ) : Set Tree := {T | FiniteVertices T ∧ {u | Present T u}.ncard = n}
/-- Trees that are infinite or have at least `n` vertices (`ζ ≥ n`). -/
noncomputable def BGW.StableTrees.Attraction.sizeGeEvent (n : ℕ) : Set Tree := {T | ¬ FiniteVertices T ∨ n ≤ {u | Present T u}.ncard}
/-- Admissible size: `P_μ(ζ = n) ≠ 0`. -/
noncomputable def BGW.StableTrees.Admissible (μ : PMF ℕ) (n : ℕ) : Prop := bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0
theorem BGW.StableTrees.DiscreteForest.exactTreeLaw._proof_1 : ∀ (μ : PMF ℕ) (n : ℕ), Admissible μ n →
    IsProbabilityMeasure (bienaymeLaw μ.toMeasure)[|sizeEvent n] := by sorry
theorem BGW.StableTrees.DiscreteForest.exactTreeLaw._proof_2 : IsProbabilityMeasure (Measure.dirac leaf) := by sorry
/-- `P_μ(· | ζ = n)`; the Dirac mass at the one-vertex tree if `n` is not admissible. -/
noncomputable def BGW.StableTrees.DiscreteForest.exactTreeLaw (μ : PMF ℕ) (n : ℕ) : ProbabilityMeasure LocallyFinite.Tree :=
  if h : Admissible μ n then
    ⟨(bienaymeLaw μ.toMeasure)[|sizeEvent n], DiscreteForest.exactTreeLaw._proof_1 μ n h⟩
  else ⟨Measure.dirac leaf, DiscreteForest.exactTreeLaw._proof_2⟩
theorem BGW.StableTrees.DiscreteForest.tailTreeLaw._proof_1 : ∀ (μ : PMF ℕ) (n : ℕ),
    bienaymeLaw μ.toMeasure (Attraction.sizeGeEvent n) ≠ 0 →
    IsProbabilityMeasure (bienaymeLaw μ.toMeasure)[|Attraction.sizeGeEvent n] := by sorry
theorem BGW.StableTrees.DiscreteForest.tailTreeLaw._proof_2 : IsProbabilityMeasure (Measure.dirac leaf) := by sorry
/-- `P_μ(· | ζ ≥ n)`; the Dirac mass at the one-vertex tree if `P_μ(ζ ≥ n) = 0`. -/
noncomputable def BGW.StableTrees.DiscreteForest.tailTreeLaw (μ : PMF ℕ) (n : ℕ) : ProbabilityMeasure LocallyFinite.Tree :=
  if h : bienaymeLaw μ.toMeasure (Attraction.sizeGeEvent n) ≠ 0 then
    ⟨(bienaymeLaw μ.toMeasure)[|Attraction.sizeGeEvent n], DiscreteForest.tailTreeLaw._proof_1 μ n h⟩
  else ⟨Measure.dirac leaf, DiscreteForest.tailTreeLaw._proof_2⟩
/-- The DFS increments `(k_u - 1)` of a finite tree (empty list for infinite trees). -/
noncomputable def BGW.StableTrees.PathTail.treeIncrements (τ : LocallyFinite.Tree) : List ℤ :=
  if h : FiniteVertices τ then (PlaneTree.equivFiniteVertices.symm ⟨τ, h⟩).increments else []
/-! ## Height and contour functions -/
/-- Heights along the complete depth-first contour, including both endpoint visits. -/
noncomputable def BGW.PlaneTree.contour : PlaneTree → List ℕ :=
  PlaneTree.fold fun (cs : List (List ℕ)) =>
    (0 : ℕ) :: (List.map (fun (c : List ℕ) => List.map Nat.succ c ++ [(0 : ℕ)]) cs).flatten
/-- The contour at integer time `m`, `0` after the end of the contour. -/
noncomputable def BGW.PlaneTree.contourAt (t : PlaneTree) (m : ℕ) : ℕ := t.contour.getD m (0 : ℕ)
/-- Linear interpolation of the contour at integer times. -/
noncomputable def BGW.PlaneTree.contourLin (t : PlaneTree) (s : ℝ) : ℝ :=
  ((1 : ℝ) - (s - (↑⌊s⌋₊ : ℝ))) * (↑(t.contourAt ⌊s⌋₊) : ℝ) + (s - (↑⌊s⌋₊ : ℝ)) * (↑(t.contourAt (⌊s⌋₊ + (1 : ℕ))) : ℝ)
/-- The contour function `C_s(τ)` (`0` after time `2(ζ-1)`) of a finite tree; `0` for an infinite tree. -/
noncomputable def BGW.StableTrees.ExactContour.treeContourLin (τ : LocallyFinite.Tree) (s : ℝ) : ℝ :=
  if h : FiniteVertices τ then (PlaneTree.equivFiniteVertices.symm ⟨τ, h⟩).contourLin s else (0 : ℝ)
/-- All vertex addresses, listed in root-first depth-first order. -/
noncomputable def BGW.PlaneTree.vertices : PlaneTree → List (List ℕ) :=
  PlaneTree.fold fun (vs : List (List (List ℕ))) =>
    [] :: (List.mapIdx (fun (i : ℕ) (v : List (List ℕ)) => List.map (fun (u : List ℕ) => i :: u) v) vs).flatten
/-- DFS heights extended by `0`: `|v_i|` for `i < size`, and `0` for `i ≥ size`. -/
noncomputable def BGW.PlaneTree.heightSeq (t : PlaneTree) (i : ℕ) : ℕ := (Option.map List.length t.vertices[i]?).getD (0 : ℕ)
/-- Linear interpolation of the heights at integer times. -/
noncomputable def BGW.PlaneTree.heightLin (t : PlaneTree) (u : ℝ) : ℝ :=
  ((1 : ℝ) - (u - (↑⌊u⌋₊ : ℝ))) * (↑(t.heightSeq ⌊u⌋₊) : ℝ) + (u - (↑⌊u⌋₊ : ℝ)) * (↑(t.heightSeq (⌊u⌋₊ + (1 : ℕ))) : ℝ)
/-- The height function `H_u(τ)` (linear interpolation, `0` after `ζ`) of a finite tree; `0` for an infinite tree. -/
noncomputable def BGW.StableTrees.TailPair.treeHeightLin (τ : LocallyFinite.Tree) (u : ℝ) : ℝ :=
  if h : FiniteVertices τ then (PlaneTree.equivFiniteVertices.symm ⟨τ, h⟩).heightLin u else (0 : ℝ)
theorem BGW.StableTrees.TailPair.treeHeightPath._proof_1 : ∀ (B : ℕ → ℝ) (n : ℕ) (T : ℝ≥0) (τ : LocallyFinite.Tree),
    Continuous (TailPair.treeHeightLin τ) → Continuous ((fun (x : Icc (0 : ℝ) (T : ℝ)) => B n / n) *
      fun (t : Icc (0 : ℝ) (T : ℝ)) => TailPair.treeHeightLin τ ((n : ℝ) * (t : ℝ))) := by sorry
/-- `t ↦ (B n / n) H_{nt}(τ)` on `[0,T]` (junk `0` if the interpolation were discontinuous, which it never is). -/
noncomputable def BGW.StableTrees.TailPair.treeHeightPath (B : ℕ → ℝ) (n : ℕ) (T : ℝ≥0) (τ : LocallyFinite.Tree) :
    C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) :=
  if h : Continuous (TailPair.treeHeightLin τ) then
    ⟨fun t => B n / n * TailPair.treeHeightLin τ ((n : ℝ) * (t : ℝ)), TailPair.treeHeightPath._proof_1 B n T τ h⟩
  else 0
theorem BGW.StableTrees.ExactContour.treeContourPath._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
theorem BGW.StableTrees.ExactContour.treeContourPath._proof_2 : ∀ (B : ℕ → ℝ) (n : ℕ) (T : ℝ≥0) (τ : LocallyFinite.Tree),
    Continuous (ExactContour.treeContourLin τ) →
    Continuous ((fun (x : Icc (0 : ℝ) (T : ℝ)) => B n / n) * fun (t : Icc (0 : ℝ) (T : ℝ)) =>
      ExactContour.treeContourLin τ (twoReal[BGW.StableTrees.ExactContour.treeContourPath._proof_1] * (n : ℝ) * (t : ℝ))) := by sorry
/-- `t ↦ (B n / n) C_{2nt}(τ)` on `[0,T]` (junk `0` if the interpolation were discontinuous, which it never is). -/
noncomputable def BGW.StableTrees.ExactContour.treeContourPath (B : ℕ → ℝ) (n : ℕ) (T : ℝ≥0) (τ : LocallyFinite.Tree) :
    C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) :=
  if h : Continuous (ExactContour.treeContourLin τ) then
    ⟨fun t => B n / n * ExactContour.treeContourLin τ
        (twoReal[BGW.StableTrees.ExactContour.treeContourPath._proof_1] * (n : ℝ) * (t : ℝ)),
      ExactContour.treeContourPath._proof_2 B n T τ h⟩
  else 0
/-- The (height, contour) pair `((B n / n) H_{nt}, (B n / n) C_{2nt})` on `[0,1]`. -/
noncomputable def BGW.StableTrees.ExactContour.heightContourPath (B : ℕ → ℝ) (n : ℕ) (τ : LocallyFinite.Tree) :
    C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ) :=
  (TailPair.treeHeightPath B n 1 τ, ExactContour.treeContourPath B n 1 τ)

/-! ## Skorokhod path space -/
namespace BGW.Skorokhod
/-- The Skorokhod space `D([0,T], E)` of càdlàg paths on `[0,T]`. -/
structure D (T : ℝ) (E : Type*) [TopologicalSpace E] where
  /-- The underlying path. -/
  toFun : Set.Icc (0 : ℝ) T → E
  /-- The path is càdlàg. -/
  isCadlag' : IsCadlag toFun
variable {T : ℝ} {E : Type*}
theorem instFunLikeDElemRealIccOfNat._proof_1 [TopologicalSpace E] (f g : D T E) : f.toFun = g.toFun → f = g := by sorry
/-- Evaluation of a càdlàg path as its underlying function. -/
noncomputable def instFunLikeDElemRealIccOfNat [TopologicalSpace E] : FunLike (D T E) (Set.Icc (0 : ℝ) T) E :=
  ⟨D.toFun, fun f g h => instFunLikeDElemRealIccOfNat._proof_1 f g h⟩
attribute [instance, instance_reducible] instFunLikeDElemRealIccOfNat
/-- Increasing order isomorphisms of the interval `[0,T]`. -/
abbrev TimeChange (T : ℝ) := Set.Icc (0 : ℝ) T ≃o Set.Icc (0 : ℝ) T
/-- Billingsley's Skorokhod J1 distance: `d(f,g) = inf_σ max (sup_t |σ t - t|) (sup_t dist (f t) (g (σ t)))`. -/
noncomputable def j1Dist [PseudoMetricSpace E] (f g : D T E) : ℝ :=
  ⨅ σ : TimeChange T, max (⨆ t, |((σ t : ℝ)) - t|) (⨆ t, dist (f t) (g (σ t)))
variable [MetricSpace E]
theorem instMetricSpace._proof_1 (f : D T E) : j1Dist f f = 0 := by sorry
theorem instMetricSpace._proof_2 (f g : D T E) : j1Dist f g = j1Dist g f := by sorry
theorem instMetricSpace._proof_3 (x y : D T E) : 0 ≤ j1Dist x y := by sorry
theorem instMetricSpace._proof_5 (f g h : D T E) : j1Dist f h ≤ j1Dist f g + j1Dist g h := by sorry
set_option backward.privateInPublic.warn false in
open private dist_nonneg' from Mathlib.Topology.MetricSpace.Pseudo.Defs in
theorem instMetricSpace._proof_6 (x y : D T E) :
    ENNReal.ofNNReal (NNReal.mk (j1Dist x y) (@dist_nonneg' (D T E) x y j1Dist (fun f => instMetricSpace._proof_1 f)
      (fun f g => instMetricSpace._proof_2 f g) (fun f g h => instMetricSpace._proof_5 f g h))) =
      ENNReal.ofReal (j1Dist x y) := by sorry
theorem instMetricSpace._proof_7 :
    @uniformity (D T E) (UniformSpace.ofDist j1Dist (fun f => instMetricSpace._proof_1 f)
      (fun f g => instMetricSpace._proof_2 f g) (fun f g h => instMetricSpace._proof_5 f g h)) =
      ⨅ ε > 0, 𝓟 {p : D T E × D T E | j1Dist p.1 p.2 < ε} := by sorry
theorem instMetricSpace._proof_8 :
    (@Bornology.cobounded (D T E) (Bornology.ofDist j1Dist (fun f g => instMetricSpace._proof_2 f g)
      (fun f g h => instMetricSpace._proof_5 f g h))).sets =
      {s | ∃ C : ℝ, ∀ x ∈ sᶜ, ∀ y ∈ sᶜ, j1Dist x y ≤ C} := by sorry
theorem instMetricSpace._proof_9 {x y : D T E} : j1Dist x y = 0 → x = y := by sorry
/-- The J1 metric space structure, with distance `j1Dist`. -/
noncomputable def instMetricSpace : MetricSpace (D T E) :=
  @MetricSpace.mk (D T E)
    (@PseudoMetricSpace.mk (D T E) ⟨j1Dist⟩ (fun f => instMetricSpace._proof_1 f)
      (fun f g => instMetricSpace._proof_2 f g) (fun f g h => instMetricSpace._proof_5 f g h)
      (fun x y => ENNReal.ofNNReal (NNReal.mk (j1Dist x y) (instMetricSpace._proof_3 x y))) instMetricSpace._proof_6
      (UniformSpace.ofDist j1Dist (fun f => instMetricSpace._proof_1 f) (fun f g => instMetricSpace._proof_2 f g)
        (fun f g h => instMetricSpace._proof_5 f g h)) instMetricSpace._proof_7
      (Bornology.ofDist j1Dist (fun f g => instMetricSpace._proof_2 f g) (fun f g h => instMetricSpace._proof_5 f g h))
      instMetricSpace._proof_8)
    (@instMetricSpace._proof_9 T E _)
attribute [instance, instance_reducible] instMetricSpace
/-- The measurable structure on the Skorokhod space is the Borel structure of J1. -/
noncomputable def instMeasurableSpace : MeasurableSpace (D T E) := borel (D T E)
attribute [instance, instance_reducible] instMeasurableSpace
theorem instBorelSpace : BorelSpace (D T E) := by sorry
attribute [instance] instBorelSpace
end BGW.Skorokhod
open BGW.Skorokhod
local notation "paths[" T "]" => @BGW.Skorokhod.D T ℝ (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real Real.pseudoMetricSpace))
theorem BGW.Skorokhod.isCadlag_stepPath : ∀ {T : ℝ} (n : ℕ) (b : ℝ) (ω : ℕ → ℝ),
  IsCadlag fun (t : (↑(Icc (0 : ℝ) T) : Type)) => partialSum ω ⌊(↑n : ℝ) * (↑t : ℝ)⌋₊ / b := by sorry
/-- The càdlàg floor-step path `t ↦ S_{⌊n t⌋} / b` on `[0,T]`. -/
noncomputable def BGW.Skorokhod.realStepPath (T : ℝ) (n : ℕ) (b : ℝ) (ω : ℕ → ℝ) : D T ℝ :=
  { toFun := fun (t : (↑(Icc (0 : ℝ) T) : Type)) => partialSum ω ⌊(↑n : ℝ) * (↑t : ℝ)⌋₊ / b,
    isCadlag' := isCadlag_stepPath n b ω : D T ℝ }

/-! ## Stable processes and excursions -/
/-- The local càdlàg carrier: càdlàg real paths on `ℝ≥0`. -/
noncomputable def BGW.Skorokhod.DLoc : Type := { f : ℝ≥0 → ℝ // IsCadlag f }
attribute [reducible] BGW.Skorokhod.DLoc
/-- Valid (path, tag) pairs: the path starts at `0`, is nonnegative, and vanishes at and after the tag. -/
noncomputable def BGW.StableTrees.IsExcursionTag (p : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type)) : Prop :=
  (↑p.1 : ℝ≥0 → ℝ) (0 : ℝ≥0) = (0 : ℝ) ∧
    (∀ (t : ℝ≥0), (0 : ℝ) ≤ (↑p.1 : ℝ≥0 → ℝ) t) ∧ ∀ (t : ℝ≥0), (↑p.2 : ℝ≥0) ≤ t → (↑p.1 : ℝ≥0 → ℝ) t = (0 : ℝ)
/-- The tagged excursion carrier (Borel subtype of `DLoc × Ioi 0`). -/
noncomputable def BGW.StableTrees.Excursion : Type := { p : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type) // IsExcursionTag p }
attribute [reducible] BGW.StableTrees.Excursion
/-- Evaluation at time `t`. -/
noncomputable def BGW.Skorokhod.DLoc.eval (t : ℝ≥0) (f : DLoc) : ℝ := (↑f : ℝ≥0 → ℝ) t
/-- The evaluation σ-algebra: the supremum of the pullbacks of the Borel σ-algebra of `ℝ` under all evaluations. -/
noncomputable def BGW.Skorokhod.DLoc.instMeasurableSpace : MeasurableSpace DLoc :=
  @iSup (MeasurableSpace DLoc) NNReal (@ConditionallyCompletePartialOrderSup.toSupSet (MeasurableSpace DLoc)
    (@ConditionallyCompletePartialOrder.toConditionallyCompletePartialOrderSup (MeasurableSpace DLoc)
    (@ConditionallyCompleteLattice.toConditionallyCompletePartialOrder (MeasurableSpace DLoc)
    (@CompleteLattice.toConditionallyCompleteLattice (MeasurableSpace DLoc) (@MeasurableSpace.instCompleteLattice DLoc))))) fun t =>
    @MeasurableSpace.comap DLoc Real (DLoc.eval t) (@inferInstance (MeasurableSpace Real) Real.measurableSpace)
attribute [instance, instance_reducible] BGW.Skorokhod.DLoc.instMeasurableSpace
/-- The subspace sigma-algebra on excursion tags, inherited from local paths and positive lifetimes. -/
noncomputable def BGW.StableTrees.instMeasurableSpaceExcursion : MeasurableSpace Excursion :=
  (inferInstance : MeasurableSpace {p : DLoc × Set.Ioi (0 : ℝ≥0) // IsExcursionTag p})
attribute [instance, instance_reducible] BGW.StableTrees.instMeasurableSpaceExcursion
theorem BGW.StableTrees.zeroLoc._proof_1 : IsCadlag fun (x : ℝ≥0) => (0 : ℝ) := by sorry
/-- The constant zero local path. -/
noncomputable def BGW.StableTrees.zeroLoc : DLoc := (⟨fun (x : ℝ≥0) => (0 : ℝ), zeroLoc._proof_1⟩ : { f : ℝ≥0 → ℝ // IsCadlag f })
theorem BGW.StableTrees.junkExcursion._proof_2 : (1 : ℝ≥0) ∈ Ioi (0 : ℝ≥0) := by sorry
theorem BGW.StableTrees.junkExcursion._proof_1 : IsExcursionTag (zeroLoc, (⟨(1 : ℝ≥0), mem_Ioi.mpr (@one_pos NNReal NNReal.instZero NNReal.instOne NNReal.instPartialOrder
  (@FloorSemiring.instZeroLEOneClass NNReal NNReal.instSemiring NNReal.instPartialOrder NNReal.instFloorSemiring)
  (@NeZero.charZero_one NNReal (@AddCommMonoidWithOne.toAddMonoidWithOne NNReal (@NonAssocSemiring.toAddCommMonoidWithOne NNReal
  (@Semiring.toNonAssocSemiring NNReal NNReal.instSemiring))) (@FloorSemiring.instCharZero NNReal NNReal.instSemiring
  NNReal.instPartialOrder NNReal.instFloorSemiring)))⟩ : { x : ℝ≥0 // x ∈ Ioi (0 : ℝ≥0) })) := by sorry
/-- The junk excursion: zero path with tag one. -/
noncomputable def BGW.StableTrees.junkExcursion : Excursion :=
  (⟨(zeroLoc, (⟨(1 : ℝ≥0), junkExcursion._proof_2⟩ : { x : ℝ≥0 // x ∈ Ioi (0 : ℝ≥0) })), junkExcursion._proof_1⟩ :
    { p : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type) // IsExcursionTag p })
theorem BGW.StableTrees.toProbOrJunk._proof_1 : IsProbabilityMeasure (Measure.dirac junkExcursion) := by sorry
/-- Probability-measure packaging with a junk `dirac junkExcursion` branch. -/
noncomputable def BGW.StableTrees.toProbOrJunk (μ : Measure Excursion) : ProbabilityMeasure Excursion :=
  if h : IsProbabilityMeasure μ then (⟨μ, h⟩ : { μ : Measure Excursion // IsProbabilityMeasure μ })
  else (⟨Measure.dirac junkExcursion, toProbOrJunk._proof_1⟩ : { μ : Measure Excursion // IsProbabilityMeasure μ })
theorem BGW.StableTrees.unitExcursionMeasure._proof_1 : @IsScalarTower ENNReal ENNReal ENNReal (@Algebra.toSMul ENNReal ENNReal ENNReal.instCommSemiring (@CommSemiring.toSemiring ENNReal
  ENNReal.instCommSemiring) (@Algebra.id ENNReal ENNReal.instCommSemiring)) (@instSMulOfMul ENNReal (@Distrib.toMul ENNReal
  (@instDistribOfSemiring ENNReal (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring)))) (@Algebra.toSMul ENNReal ENNReal
  ENNReal.instCommSemiring (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring) (@Algebra.id ENNReal
  ENNReal.instCommSemiring)) := by sorry
-- The development's scalar action of `ℝ≥0∞` on excursion measures, spelled out (no value change).
local notation "smulExc" => @HSMul.hSMul ENNReal (@Measure Excursion instMeasurableSpaceExcursion) (@Measure Excursion instMeasurableSpaceExcursion)
    (@instHSMul ENNReal (@Measure Excursion instMeasurableSpaceExcursion) (@Measure.instSMul Excursion ENNReal
    instMeasurableSpaceExcursion (@instSMulOfMul ENNReal (@Distrib.toMul ENNReal (@instDistribOfSemiring ENNReal
    (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring)))) BGW.StableTrees.unitExcursionMeasure._proof_1))
theorem BGW.StableTrees.isCadlag_scaleLoc : ∀ (θ : ℝ) (c : (↑(Ioi (0 : ℝ)) : Type)) (f : DLoc),
  IsCadlag fun (t : ℝ≥0) => (↑c : ℝ) ^ ((1 : ℝ) / θ) * (↑f : ℝ≥0 → ℝ) (t / (↑c : ℝ).toNNReal) := by sorry
/-- Scaling of the underlying path: `t ↦ c^(1/θ) * f (t / c)`. -/
noncomputable def BGW.StableTrees.scaleLoc (θ : ℝ) (c : (↑(Ioi (0 : ℝ)) : Type)) (f : DLoc) : DLoc :=
  (⟨fun (t : ℝ≥0) => (↑c : ℝ) ^ ((1 : ℝ) / θ) * (↑f : ℝ≥0 → ℝ) (t / (↑c : ℝ).toNNReal), isCadlag_scaleLoc θ c f⟩ :
    { f : ℝ≥0 → ℝ // IsCadlag f })
/-- The path coordinate. -/
noncomputable def BGW.StableTrees.Excursion.path (e : Excursion) : DLoc := (↑e : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type)).1
/-- The tagged lifetime `ζ`. -/
noncomputable def BGW.StableTrees.Excursion.lifetime (e : Excursion) : ℝ≥0 := (↑(↑e : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type)).2 : ℝ≥0)
theorem BGW.StableTrees.excursionScale._proof_1 : ∀ (c : Set.Ioi (0 : ℝ)) (e : Excursion), zeroRSemiring <ᵣ mulRSemiring (coeNNSemiring (Real.toNNReal c.val)) (coeNNSemiring e.lifetime) := by sorry
theorem BGW.StableTrees.Excursion.lifetime_pos : ∀ (e : Excursion), (0 : ℝ≥0) < e.lifetime := by sorry
theorem BGW.StableTrees.isExcursionTag_scale : ∀ (θ : ℝ) (c : (↑(Ioi (0 : ℝ)) : Type)) (e : Excursion),
  IsExcursionTag
    (scaleLoc θ c e.path,
      (⟨(↑c : ℝ).toNNReal * e.lifetime, mul_pos (Real.toNNReal_pos.mpr c.property) (Excursion.lifetime_pos e)⟩ :
        { x : ℝ≥0 // x ∈ Ioi (0 : ℝ≥0) })) := by sorry
/-- Excursion scaling `S_c`: path `c^(1/θ) e(t/c)`, lifetime `c ζ`. -/
noncomputable def BGW.StableTrees.excursionScale (θ : ℝ) (c : (↑(Ioi (0 : ℝ)) : Type)) (e : Excursion) : Excursion :=
  (⟨(scaleLoc θ c e.path,
        (⟨(↑c : ℝ).toNNReal * e.lifetime, excursionScale._proof_1 c e⟩ : { x : ℝ≥0 // x ∈ Ioi (0 : ℝ≥0) })),
      isExcursionTag_scale θ c e⟩ : { p : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type) // IsExcursionTag p })
theorem BGW.StableTrees.normalizeExc._proof_1 : ∀ (e : Excursion), zeroRField <ᵣ invRField (↑e.lifetime : ℝ) := by sorry
/-- Normalization: rescale to lifetime one, `S_{1/ζ} e`. -/
noncomputable def BGW.StableTrees.normalizeExc (θ : ℝ) (e : Excursion) : Excursion :=
  excursionScale θ (⟨(↑e.lifetime : ℝ)⁻¹, normalizeExc._proof_1 e⟩ : { x : ℝ // x ∈ Ioi (0 : ℝ) }) e
/-- `inf {t | f t < x}` (strict passage downward). -/
noncomputable def BGW.Skorokhod.DLoc.strictPassageBelow (x : ℝ) (f : DLoc) : WithTop ℝ≥0 :=
  ⨅ (t : ℝ≥0), ⨅ (_ : (↑f : ℝ≥0 → ℝ) t < x), (↑t : WithTop ℝ≥0)
/-- The first passage time below `-x`, as a process indexed by the level `x ≥ 0`. -/
noncomputable def BGW.StableTrees.firstPassageBelow (x : ℝ≥0) (f : DLoc) : WithTop ℝ≥0 := DLoc.strictPassageBelow (-(↑x : ℝ)) f
/-- The left limit `T_{x-} = sup_{y<x} T_y` of the passage process (junk `0` where some `T_y = ⊤`). -/
noncomputable def BGW.StableTrees.passageTimeMinus (x : ℝ≥0) (f : DLoc) : ℝ≥0 :=
  WithTop.untopD (0 : ℝ≥0) (⨆ (y : (↑(Iio x) : Type)), firstPassageBelow (↑y : ℝ≥0) f)
/-- The `ℝ≥0`-valued passage time `T_x` (junk value `0` on `{T_x = ⊤}`). -/
noncomputable def BGW.StableTrees.passageTime (x : ℝ≥0) (f : DLoc) : ℝ≥0 := WithTop.untopD (0 : ℝ≥0) (firstPassageBelow x f)
/-- The positive jump levels of the passage process: `{x > 0 | T_{x-} < T_x}`. -/
noncomputable def BGW.StableTrees.passageJumpSet (f : DLoc) : Set ℝ≥0 := {x : ℝ≥0 | (0 : ℝ≥0) < x ∧ passageTimeMinus x f < passageTime x f}
/-- Cut-validity: `g<d`, `f d=f g`, and `f≥f g` on `[g,d]`. -/
noncomputable def BGW.StableTrees.cutValid (g : ℝ≥0) (d : ℝ≥0) (f : DLoc) : Prop :=
  g < d ∧ (↑f : ℝ≥0 → ℝ) d = (↑f : ℝ≥0 → ℝ) g ∧ ∀ (t : ℝ≥0), g ≤ t → t ≤ d → (↑f : ℝ≥0 → ℝ) g ≤ (↑f : ℝ≥0 → ℝ) t
theorem BGW.StableTrees.isCadlag_stopLoc : ∀ (a : ℝ≥0) (f : DLoc), IsCadlag fun (t : ℝ≥0) => (↑f : ℝ≥0 → ℝ) (min t a) := by sorry
/-- Stopping a local path at a deterministic time: `t ↦ f (min t a)`. -/
noncomputable def BGW.StableTrees.stopLoc (a : ℝ≥0) (f : DLoc) : DLoc :=
  (⟨fun (t : ℝ≥0) => (↑f : ℝ≥0 → ℝ) (min t a), isCadlag_stopLoc a f⟩ : { f : ℝ≥0 → ℝ // IsCadlag f })
theorem BGW.Skorokhod.DLoc.shift._proof_2 : ∀ (s : ℝ≥0) (f : DLoc), IsCadlag fun (u : ℝ≥0) => (↑f : ℝ≥0 → ℝ) (s + u) - (↑f : ℝ≥0 → ℝ) s := by sorry
/-- Centered shift: `u ↦ f (s + u) - f s`. -/
noncomputable def BGW.Skorokhod.DLoc.shift (s : ℝ≥0) (f : DLoc) : DLoc :=
  (⟨fun (u : ℝ≥0) => (↑f : ℝ≥0 → ℝ) (s + u) - (↑f : ℝ≥0 → ℝ) s, DLoc.shift._proof_2 s f⟩ : { f : ℝ≥0 → ℝ // IsCadlag f })
/-- The path of the cut of `f` between times `g` and `d`: `t ↦ f (min (g+t) d) - f g`. -/
noncomputable def BGW.StableTrees.cutPath (g : ℝ≥0) (d : ℝ≥0) (f : DLoc) : DLoc := stopLoc (d - g) (DLoc.shift g f)
theorem BGW.StableTrees.excursionCut._proof_1 : ∀ (g d : NNReal) (f : DLoc), cutValid g d f → @LT.lt NNReal (@Preorder.toLT NNReal (@PartialOrder.toPreorder NNReal
  NNReal.instPartialOrder)) (@OfNat.ofNat NNReal (nat_lit 0) (@Zero.toOfNat0 NNReal (@AddZero.toZero NNReal (@AddZeroClass.toAddZero
  NNReal (@AddMonoid.toAddZeroClass NNReal (@AddCommMonoid.toAddMonoid NNReal (@Semiring.toAddCommMonoid NNReal
  NNReal.instSemiring))))))) (@HSub.hSub NNReal NNReal NNReal (@instHSub NNReal NNReal.instSub) d g) := by sorry
theorem BGW.StableTrees.isExcursionTag_cutPath : ∀ {g d : ℝ≥0} {f : DLoc} (h : cutValid g d f),
  IsExcursionTag (cutPath g d f, (⟨d - g, tsub_pos_of_lt h.left⟩ : { x : ℝ≥0 // x ∈ Ioi (0 : ℝ≥0) })) := by sorry
/-- Cut `f` on `[g,d]` to path `f(min(g+t,d))-f g` and lifetime `d-g` when valid; junk otherwise. -/
noncomputable def BGW.StableTrees.excursionCut (g : ℝ≥0) (d : ℝ≥0) (f : DLoc) : Excursion :=
  if h : cutValid g d f then
    (⟨(cutPath g d f, (⟨d - g, excursionCut._proof_1 g d f h⟩ : { x : ℝ≥0 // x ∈ Ioi (0 : ℝ≥0) })),
        isExcursionTag_cutPath h⟩ : { p : DLoc × (↑(Ioi (0 : ℝ≥0)) : Type) // IsExcursionTag p })
  else junkExcursion
/-- The excursion attached to the jump level `x`: the cut of `f` on `(T_{x-}, T_x)`. -/
noncomputable def BGW.StableTrees.jumpExcursion (x : ℝ≥0) (f : DLoc) : Excursion := excursionCut (passageTimeMinus x f) (passageTime x f) f
/-- The marked excursion point measure `∑_{x ∈ J f} δ_{(x, jumpExcursion x f)}` (zero if `J f` is not countable). -/
noncomputable def BGW.StableTrees.excursionPointMeasure (f : DLoc) : Measure (ℝ≥0 × Excursion) :=
  if (passageJumpSet f).Countable then
    Measure.sum fun (x : (↑(passageJumpSet f) : Type)) => Measure.dirac ((↑x : ℝ≥0), jumpExcursion (↑x : ℝ≥0) f)
  else (0 : Measure (ℝ≥0 × Excursion))
theorem BGW.StableTrees.stableLocalLaw._proof_2 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
theorem BGW.Skorokhod.restrict._proof_2 : ∀ {T a : ℝ}, a ≤ T → ∀ (t : (↑(Icc (0 : ℝ) a) : Type)), (0 : ℝ) ≤ᵣ (↑t : ℝ) ∧ (↑t : ℝ) ≤ᵣ T := by sorry
theorem BGW.Skorokhod.restrict._proof_1.{u_1} : ∀ {T : ℝ} {E : Type u_1} [inst : TopologicalSpace E] {a : ℝ} (haT : a ≤ T) (f : D T E),
  IsCadlag fun (t : (↑(Icc (0 : ℝ) a) : Type)) =>
    (f : (↑(Icc (0 : ℝ) T) : Type) → E)
      (⟨(↑t : ℝ), (⟨t.property.left, LE.le.trans t.property.right haT⟩ : (0 : ℝ) ≤ᵣ (↑t : ℝ) ∧ (↑t : ℝ) ≤ᵣ T)⟩ :
        { x : ℝ // x ∈ Icc (0 : ℝ) T }) := by sorry
/-- Restriction of a path on `[0,T]` to `[0,a]`. -/
noncomputable def BGW.Skorokhod.restrict.{u_1} {T : ℝ} {E : Type u_1} [arg_inst_0 : TopologicalSpace E] {a : ℝ} (haT : a ≤ T) (f : D T E) : D a E :=
  { toFun := fun (t : (↑(Icc (0 : ℝ) a) : Type)) =>
      (f : (↑(Icc (0 : ℝ) T) : Type) → E) (⟨(↑t : ℝ), restrict._proof_2 haT t⟩ : { x : ℝ // x ∈ Icc (0 : ℝ) T }),
    isCadlag' := restrict._proof_1 haT f : D a E }
theorem BGW.Skorokhod.CompatiblePaths._proof_1 : ∀ (b : ℕ → ℝ), StrictMono b → ∀ (n : ℕ), b n ≤ᵣ b n.succ := by sorry
/-- Compatible horizon families with adjacent restrictions agreeing. -/
noncomputable def BGW.Skorokhod.CompatiblePaths (b : ℕ → ℝ) (hb : StrictMono b) : Type :=
  { p : (n : ℕ) → D (b n) ℝ // ∀ (n : ℕ), Skorokhod.restrict (CompatiblePaths._proof_1 b hb n) (p (n + (1 : ℕ))) = p n }
attribute [reducible] BGW.Skorokhod.CompatiblePaths
theorem BGW.Skorokhod.strictMono_succHorizon : StrictMono fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ) := by sorry
/-- The compatible-family subtype carries its subspace measurable structure. -/
noncomputable def BGW.Skorokhod.instMeasurableSpaceCompatiblePaths (b : ℕ → ℝ) (hb : StrictMono b) : MeasurableSpace (CompatiblePaths b hb) :=
  (inferInstance : MeasurableSpace (Subtype _))
attribute [instance, instance_reducible] BGW.Skorokhod.instMeasurableSpaceCompatiblePaths
/-- The coordinate map of the compatible-family subtype. -/
noncomputable def BGW.Skorokhod.CompatiblePaths.coord {b : ℕ → ℝ} {hb : StrictMono b} (n : ℕ) (p : CompatiblePaths b hb) : D (b n) ℝ :=
  (↑p : (n : ℕ) → D (b n) ℝ) n
theorem BGW.StableTrees.stableProcessLaw._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- The stable law at time `t > 0`, image of `stableLaw θ` under `x ↦ t^{1/θ} x`. -/
noncomputable def BGW.StableTrees.stableLawAt (θ : ℝ) (t : ℝ) : ProbabilityMeasure ℝ := (stableLaw θ).map fun (x : ℝ) => t ^ ((1 : ℝ) / θ) * x
namespace BGW.StableTrees
/-- `P` is a law of a spectrally positive θ-stable Lévy process on `[0,T]` (start at `0`, independent stable increments). -/
structure IsStableLevyLaw (θ T : ℝ) (P : ProbabilityMeasure (D T ℝ)) : Prop where
  /-- The path starts at zero almost surely whenever the horizon is nonnegative. -/
  start : ∀ h : 0 ≤ T, ∀ᵐ f : D T ℝ ∂(P : Measure (D T ℝ)), f ⟨0, le_rfl, h⟩ = 0
  /-- Increments along increasing times starting at zero have independent stable laws. -/
  increments : ∀ (k : ℕ) (t : Fin (k + 1) → Set.Icc (0 : ℝ) T), StrictMono t → (t 0 : ℝ) = 0 →
    Measure.map (fun f : D T ℝ => fun i : Fin k => f (t i.succ) - f (t i.castSucc)) (P : Measure (D T ℝ)) =
      Measure.pi (fun i : Fin k => (stableLawAt θ ((t i.succ : ℝ) - t i.castSucc) : Measure ℝ))
end BGW.StableTrees
theorem BGW.StableTrees.stableProcessLaw._proof_2 : ∀ (θ T : ℝ), ((1 : ℝ) < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableProcessLaw._proof_1]) ∧ (0 : ℝ) < T → ∃ (P : ProbabilityMeasure (D T ℝ)), IsStableLevyLaw θ T P := by sorry
theorem BGW.Skorokhod.ofContinuous._proof_1.{u_1} : ∀ {T : ℝ} {E : Type u_1} [inst : TopologicalSpace E] (f : C((↑(Icc (0 : ℝ) T) : Type), E)),
  IsCadlag (⇑f : (↑(Icc (0 : ℝ) T) : Type) → E) := by sorry
/-- A continuous path, seen as a càdlàg path. -/
noncomputable def BGW.Skorokhod.ofContinuous.{u_1} {T : ℝ} {E : Type u_1} [arg_inst_0 : TopologicalSpace E] (f : C((↑(Icc (0 : ℝ) T) : Type), E)) : D T E :=
  { toFun := (⇑f : (↑(Icc (0 : ℝ) T) : Type) → E), isCadlag' := ofContinuous._proof_1 f : D T E }
theorem BGW.StableTrees.stableProcessLaw._proof_3 : ∀ (T : ℝ), IsProbabilityMeasure (Measure.dirac (ofContinuous (ContinuousMap.const (↑(Icc (0 : ℝ) T) : Type) (0 : ℝ)))) := by sorry
/-- The law of the spectrally positive `θ`-stable Lévy process on `[0,T]` (junk unless `1 < θ ≤ 2` and `0 < T`). -/
noncomputable def BGW.StableTrees.stableProcessLaw (θ : ℝ) (T : ℝ) : ProbabilityMeasure (D T ℝ) :=
  if h : ((1 : ℝ) < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableProcessLaw._proof_1]) ∧ (0 : ℝ) < T then Classical.choose (stableProcessLaw._proof_2 θ T h)
  else (⟨Measure.dirac (ofContinuous (ContinuousMap.const (↑(Icc (0 : ℝ) T) : Type) (0 : ℝ))), stableProcessLaw._proof_3 T⟩ :
      { μ : Measure (D T ℝ) // IsProbabilityMeasure μ })
theorem BGW.StableTrees.stableLocalLaw._proof_3 : ∀ (θ : ℝ),
  (1 : ℝ) < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableLocalLaw._proof_2] →
    ∃ (x : ProbabilityMeasure (CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon)),
      ∀ (n : ℕ), Measure.map (CompatiblePaths.coord n)
            (↑x : Measure (CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon)) =
          (↑(stableProcessLaw θ ((↑n : ℝ) + (1 : ℝ))) : Measure (D ((↑n : ℝ) + (1 : ℝ)) ℝ)) := by sorry
theorem BGW.Skorokhod.DLoc.toCompatible._proof_3 : ∀ (n : ℕ), (↑n : ℝ) + (1 : ℝ) ≤ᵣ (↑n.succ : ℝ) + (1 : ℝ) := by sorry
theorem BGW.Skorokhod.DLoc.restrict._proof_2 : ∀ (T : ℝ≥0) (t : (↑(Icc (0 : ℝ) (↑T : ℝ)) : Type)), (0 : ℝ) ≤ᵣ (↑t : ℝ) := by sorry
theorem BGW.Skorokhod.DLoc.restrict._proof_1 : ∀ (T : ℝ≥0) (f : DLoc),
  IsCadlag fun (t : (↑(Icc (0 : ℝ) (↑T : ℝ)) : Type)) =>
    (↑f : ℝ≥0 → ℝ) (⟨(↑t : ℝ), t.property.left⟩ : { r : ℝ // (0 : ℝ) ≤ r }) := by sorry
/-- Restriction to `[0, T]`, as an element of the compact path space. -/
noncomputable def BGW.Skorokhod.DLoc.restrict (T : ℝ≥0) (f : DLoc) : D (↑T : ℝ) ℝ :=
  { toFun := fun (t : (↑(Icc (0 : ℝ) (↑T : ℝ)) : Type)) =>
      (↑f : ℝ≥0 → ℝ) (⟨(↑t : ℝ), DLoc.restrict._proof_2 T t⟩ : { r : ℝ // (0 : ℝ) ≤ r }),
    isCadlag' := DLoc.restrict._proof_1 T f : D (↑T : ℝ) ℝ }
theorem BGW.Skorokhod.DLoc.toCompatible._proof_1 : ∀ (n : ℕ), (0 : ℝ) ≤ (↑n : ℝ) + (1 : ℝ) := by sorry
theorem BGW.Skorokhod.DLoc.toCompatible._proof_2 : ∀ (f : DLoc) (n : Nat), @Eq (paths[(unitHorizons n)]) (@Skorokhod.restrict (unitHorizons (Nat.succ n)) Real
  (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real Real.pseudoMetricSpace)) (unitHorizons n)
  (CompatiblePaths._proof_1 unitHorizons strictMono_succHorizon n) ((fun n => DLoc.restrict (@Subtype.mk Real (fun r => @LE.le Real
  Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) r) (@HAdd.hAdd Real Real Real (@instHAdd Real
  Real.instAdd) (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))
  (DLoc.toCompatible._proof_1 n)) f) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1)
  (instOfNatNat (nat_lit 1)))))) ((fun n => DLoc.restrict (@Subtype.mk Real (fun r => @LE.le Real Real.instLE (@OfNat.ofNat Real
  (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) r) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@Nat.cast Real
  Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (DLoc.toCompatible._proof_1 n)) f) n) := by sorry
/-- The compatible integer-horizon family of a local path (horizons `n + 1`). -/
noncomputable def BGW.Skorokhod.DLoc.toCompatible : DLoc → CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon :=
  fun f => @Subtype.mk ((n : Nat) → paths[(unitHorizons n)]) (fun p => ∀ (n : Nat), @Eq (paths[(unitHorizons n)]) (@Skorokhod.restrict
    (unitHorizons (Nat.succ n)) Real (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real
    Real.pseudoMetricSpace)) (unitHorizons n) (DLoc.toCompatible._proof_3 n) (p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (p n)) (fun n => DLoc.restrict (@Subtype.mk Real (fun r => @LE.le
    Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) r) (@HAdd.hAdd Real Real Real (@instHAdd Real
    Real.instAdd) (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))
    (DLoc.toCompatible._proof_1 n)) f) (DLoc.toCompatible._proof_2 f)
theorem BGW.Skorokhod.DLoc.glue._proof_3 : ∀ (t : ℝ≥0), (0 : ℝ) ≤ᵣ (↑t : ℝ) ∧ (↑t : ℝ) ≤ᵣ (↑⌈(↑t : ℝ)⌉₊ : ℝ) + (1 : ℝ) := by sorry
theorem BGW.Skorokhod.DLoc.glue._proof_1 : ∀ (t : ℝ≥0), (↑t : ℝ) ≤ᵣ (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) ⌈(↑t : ℝ)⌉₊ := by sorry
theorem BGW.Skorokhod.DLoc.glue._proof_2 : ∀ (p : CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon),
  IsCadlag fun (t : ℝ≥0) =>
    ((↑p : (n : ℕ) → D ((fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) n) ℝ) ⌈(↑t : ℝ)⌉₊ :
        (↑(Icc (0 : ℝ) ((fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) ⌈(↑t : ℝ)⌉₊)) : Type) → ℝ)
      (⟨(↑t : ℝ),
          (⟨t.property, DLoc.glue._proof_1 t⟩ :
            (0 : ℝ) ≤ᵣ (↑t : ℝ) ∧ (↑t : ℝ) ≤ᵣ (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) ⌈(↑t : ℝ)⌉₊)⟩ :
        { x : ℝ // x ∈ Icc (0 : ℝ) ((fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) ⌈(↑t : ℝ)⌉₊) }) := by sorry
/-- Gluing: a compatible integer-horizon family determines a local càdlàg path. -/
noncomputable def BGW.Skorokhod.DLoc.glue : CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon → DLoc :=
  fun p => @Subtype.mk (NNReal → Real) (fun f => @IsCadlag NNReal Real NNReal.instTopologicalSpace (@PartialOrder.toPreorder NNReal
    NNReal.instPartialOrder) (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real Real.pseudoMetricSpace))
    f) (fun t => @DFunLike.coe (paths[(unitHorizons (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real
    Real.instRing Real.linearOrder Real.instFloorRing) (NNReal.toReal t)))]) (@Elem Real (@Icc Real Real.instPreorder (@OfNat.ofNat
    Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (unitHorizons (@Nat.ceil Real Real.semiring Real.partialOrder
    (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (NNReal.toReal t))))) (fun x => Real)
    (@instFunLikeDElemRealIccOfNat (unitHorizons (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real
    Real.instRing Real.linearOrder Real.instFloorRing) (NNReal.toReal t))) Real (@UniformSpace.toTopologicalSpace Real
    (@PseudoMetricSpace.toUniformSpace Real Real.pseudoMetricSpace))) (@Subtype.val ((n : Nat) → paths[(unitHorizons n)]) (fun p => ∀
    (n : Nat), @Eq (paths[(unitHorizons n)]) (@Skorokhod.restrict (unitHorizons (Nat.succ n)) Real (@UniformSpace.toTopologicalSpace
    Real (@PseudoMetricSpace.toUniformSpace Real Real.pseudoMetricSpace)) (unitHorizons n) (DLoc.toCompatible._proof_3 n) (p
    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (p n)) p
    (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder
    Real.instFloorRing) (NNReal.toReal t))) (@Subtype.mk Real (fun x => @Membership.mem Real (Set Real) (@Set.instMembership Real)
    (@Icc Real Real.instPreorder (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (unitHorizons (@Nat.ceil Real
    Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (NNReal.toReal
    t)))) x) (NNReal.toReal t) (DLoc.glue._proof_3 t))) (DLoc.glue._proof_2 p)
theorem BGW.Skorokhod.DLoc.glue_toCompatible : ∀ (f : DLoc), DLoc.glue f.toCompatible = f := by sorry
theorem BGW.Skorokhod.DLoc.toCompatible_glue : ∀ (p : CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon), (DLoc.glue p).toCompatible = p := by sorry
theorem BGW.Skorokhod.DLoc.measurableEquivCompatible._proof_1 : Measurable
  (⇑{ toFun := DLoc.toCompatible, invFun := DLoc.glue, left_inv := DLoc.glue_toCompatible, right_inv := DLoc.toCompatible_glue :
        DLoc ≃ CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon } :
    DLoc → CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon) := by sorry
theorem BGW.Skorokhod.DLoc.measurableEquivCompatible._proof_2 : Measurable
  (⇑{ toFun := DLoc.toCompatible, invFun := DLoc.glue, left_inv := DLoc.glue_toCompatible, right_inv := DLoc.toCompatible_glue :
          DLoc ≃ CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon }.symm :
    CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon → DLoc) := by sorry
/-- `DLoc` is measurably equivalent to the compatible families of restrictions to `[0, n + 1]`. -/
noncomputable def BGW.Skorokhod.DLoc.measurableEquivCompatible : DLoc ≃ᵐ CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon :=
  let __Equiv : DLoc ≃ CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon :=
    { toFun := DLoc.toCompatible, invFun := DLoc.glue, left_inv := DLoc.glue_toCompatible,
      right_inv := DLoc.toCompatible_glue :
      DLoc ≃ CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon };
  { toEquiv := __Equiv, measurable_toFun := DLoc.measurableEquivCompatible._proof_1,
    measurable_invFun := DLoc.measurableEquivCompatible._proof_2 :
    DLoc ≃ᵐ CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon }
theorem BGW.Skorokhod.DLoc.zero._proof_1 : IsCadlag fun (x : ℝ≥0) => (0 : ℝ) := by sorry
/-- The zero local path. -/
noncomputable def BGW.Skorokhod.DLoc.zero : DLoc := (⟨fun (x : ℝ≥0) => (0 : ℝ), DLoc.zero._proof_1⟩ : { f : ℝ≥0 → ℝ // IsCadlag f })
theorem BGW.StableTrees.stableLocalLaw._proof_4 : IsProbabilityMeasure (Measure.dirac DLoc.zero) := by sorry
/-- For `1<θ≤2`, the law of the stable process `X` on `ℝ≥0`, with marginals `stableProcessLaw θ (n+1)`; junk otherwise. -/
noncomputable def BGW.StableTrees.stableLocalLaw (θ : ℝ) : ProbabilityMeasure DLoc :=
  if hθ : (1 : ℝ) < θ ∧ θ ≤ twoReal[BGW.StableTrees.stableLocalLaw._proof_2] then
    (Classical.choose (stableLocalLaw._proof_3 θ hθ)).map
      (⇑DLoc.measurableEquivCompatible.symm :
        CompatiblePaths (fun (n : ℕ) => (↑n : ℝ) + (1 : ℝ)) strictMono_succHorizon → DLoc)
  else (⟨Measure.dirac DLoc.zero, stableLocalLaw._proof_4⟩ : { μ : Measure DLoc // IsProbabilityMeasure μ })
/-- The excursion measure `N` (of `X` above its infimum): `N A = ∫ μ_f ((0,1] × A) dP(f)`, `P = stableLocalLaw θ`. -/
noncomputable def BGW.StableTrees.excursionMeasure (θ : ℝ) : Measure Excursion :=
  (Measure.map (fun (f : DLoc) => Measure.map Prod.snd ((excursionPointMeasure f).restrict (Ioc (0 : ℝ≥0) (1 : ℝ≥0) ×ˢ univ)))
      (↑(stableLocalLaw θ) : Measure DLoc)).join
/-- The tail `N ↾ {ζ > a}` of the excursion measure. -/
noncomputable def BGW.StableTrees.excursionTail (θ : ℝ) (a : ℝ) : Measure Excursion :=
  (excursionMeasure θ).restrict {e : Excursion | a < (↑e.lifetime : ℝ)}
/-- The normalized excursion measure `N(· | ζ = 1) = Γ(1-1/θ) • (normalizeExc θ)_* (N ↾ {ζ > 1})`. -/
noncomputable def BGW.StableTrees.unitExcursionMeasure : ℝ → Measure Excursion :=
  fun θ => smulExc (ENNReal.ofReal (Real.Gamma (1 - 1 / θ))) (Measure.map (normalizeExc θ) (excursionTail θ 1))
/-- The law `N(· | ζ = 1)` (a totalized probability measure outside `1 < θ ≤ 2`). -/
noncomputable def BGW.StableTrees.unitExcursionLaw (θ : ℝ) : ProbabilityMeasure Excursion := toProbOrJunk (unitExcursionMeasure θ)
/-- The tail law `N(· | ζ > 1) = Γ(1-1/θ) • N ↾ {ζ > 1}` as a plain measure. -/
noncomputable def BGW.StableTrees.tailExcursionMeasure : ℝ → Measure Excursion :=
  fun θ => smulExc (ENNReal.ofReal (Real.Gamma (1 - 1 / θ))) (excursionTail θ 1)
/-- The law `N(· | ζ > 1)` (a totalized probability measure outside `1 < θ ≤ 2`). -/
noncomputable def BGW.StableTrees.tailExcursionLaw (θ : ℝ) : ProbabilityMeasure Excursion := toProbOrJunk (tailExcursionMeasure θ)
/-- Restriction of an excursion to the horizon `[0, T]`. -/
noncomputable def BGW.StableTrees.excursionRestrict (T : ℝ≥0) (e : Excursion) : D (↑T : ℝ) ℝ := DLoc.restrict T e.path
theorem BGW.StableTrees.heightRestrict._proof_1 : ∀ (T : ℝ≥0) (t : (↑(Icc (0 : ℝ) (↑T : ℝ)) : Type)), (0 : ℝ) ≤ᵣ (↑t : ℝ) := by sorry
theorem BGW.StableTrees.heightRestrict._proof_2 : ∀ (T : ℝ≥0) (x : { x : ℝ // x ∈ Icc (0 : ℝ) (↑T : ℝ) }), (0 : ℝ) ≤ᵣ (↑x : ℝ) := by sorry
theorem BGW.StableTrees.heightRestrict._proof_3 : ∀ (T : ℝ≥0),
  Continuous fun (x : { x : ℝ // x ∈ Icc (0 : ℝ) (↑T : ℝ) }) =>
    (⟨(↑x : ℝ), heightRestrict._proof_2 T x⟩ : { r : ℝ // (0 : ℝ) ≤ r }) := by sorry
/-- Restriction of a continuous function on `ℝ≥0` to `[0,T]`. -/
noncomputable def BGW.StableTrees.heightRestrict (T : ℝ≥0) (g : C(ℝ≥0, ℝ)) : C((↑(Icc (0 : ℝ) (↑T : ℝ)) : Type), ℝ) :=
  g.comp
    { toFun := fun (t : (↑(Icc (0 : ℝ) (↑T : ℝ)) : Type)) =>
        (⟨(↑t : ℝ), heightRestrict._proof_1 T t⟩ : { r : ℝ // (0 : ℝ) ≤ r }),
      continuous_toFun := heightRestrict._proof_3 T : C((↑(Icc (0 : ℝ) (↑T : ℝ)) : Type), ℝ≥0) }

/-! ## The height process -/
/-- The interval infimum `I^s_t = inf_{[s ∧ t, t]} X`. -/
noncomputable def BGW.StableTrees.futureInf (f : DLoc) (t : ℝ≥0) (s : ℝ≥0) : ℝ := ⨅ (u : (↑(Icc (min s t) t) : Type)), (↑f : ℝ≥0 → ℝ) (↑u : ℝ≥0)
/-- Occupation approximation of the height: `ε⁻¹ Leb{s ≤ t | X_s < I^s_t + ε}`. -/
noncomputable def BGW.StableTrees.heightApprox (ε : ℝ) (f : DLoc) (t : ℝ≥0) : ℝ :=
  ε⁻¹ * ((volume : Set ℝ → ℝ≥0∞)
    {s : ℝ | (0 : ℝ) ≤ s ∧ s ≤ (↑t : ℝ) ∧ (↑f : ℝ≥0 → ℝ) s.toNNReal < futureInf f t s.toNNReal + ε}).toReal
/-- Running supremum `S_t = sup_{u ≤ t} X_u`. -/
noncomputable def BGW.StableTrees.supRunning (f : DLoc) (t : ℝ≥0) : ℝ := ⨆ (u : (↑(Iic t) : Type)), (↑f : ℝ≥0 → ℝ) (↑u : ℝ≥0)
/-- The reflected-at-supremum process `S_t - X_t`. -/
noncomputable def BGW.StableTrees.supReflected (f : DLoc) (t : ℝ≥0) : ℝ := supRunning f t - (↑f : ℝ≥0 → ℝ) t
/-- Occupation approximation `ε⁻¹ · Leb{s ≤ t | S_s - X_s < ε}`. -/
noncomputable def BGW.StableTrees.supOccupation (ε : ℝ) (f : DLoc) (t : ℝ≥0) : ℝ :=
  ε⁻¹ * ((volume : Set ℝ → ℝ≥0∞) {s : ℝ | (0 : ℝ) ≤ s ∧ s ≤ (↑t : ℝ) ∧ supReflected f s.toNNReal < ε}).toReal
theorem BGW.StableTrees.supEps._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- A positive sequence strictly decreasing to `0` along which the occupation approximations converge a.s. at all times. -/
noncomputable def BGW.StableTrees.IsSupOccupationSeq (θ : ℝ) (ε : ℕ → ℝ) : Prop :=
  (∀ (k : ℕ), (0 : ℝ) < ε k) ∧ StrictAnti ε ∧ Tendsto ε atTop (𝓝 (0 : ℝ)) ∧
    ∀ᵐ (f : DLoc) ∂(↑(stableLocalLaw θ) : Measure DLoc),
      ∀ (t : ℝ≥0), ∃ (ℓ : ℝ), Tendsto (fun (k : ℕ) => supOccupation (ε k) f t) atTop (𝓝 ℓ)
theorem BGW.StableTrees.exists_isSupOccupationSeq : ∀ {θ : ℝ}, (1 : ℝ) < θ ∧ θ ≤ (2 : ℝ) → ∃ (ε : ℕ → ℝ), IsSupOccupationSeq θ ε := by sorry
/-- The chosen sequence `ε_k ↓ 0`. -/
noncomputable def BGW.StableTrees.supEps (θ : ℝ) : ℕ → ℝ :=
  if h : (1 : ℝ) < θ ∧ θ ≤ twoReal[BGW.StableTrees.supEps._proof_1] then Classical.choose (exists_isSupOccupationSeq h)
  else fun (k : ℕ) => (1 : ℝ) / ((↑k : ℝ) + (1 : ℝ))
/-- The supremum local time, the limsup of the occupation approximations along `supEps θ`. -/
noncomputable def BGW.StableTrees.supLocalTime (θ : ℝ) (f : DLoc) (t : ℝ≥0) : ℝ := limsup (fun (k : ℕ) => supOccupation (supEps θ k) f t) atTop
/-- The time-reversed process at `t`: `u ↦ X_t - X_{(t - u ∧ t)-}`. -/
noncomputable def BGW.StableTrees.reversedPath (t : ℝ≥0) (f : DLoc) (arg_a_0 : ℝ≥0) : ℝ :=
  (↑f : ℝ≥0 → ℝ) t - Function.leftLim (↑f : ℝ≥0 → ℝ) (t - min arg_a_0 t)
/-- The reversed process at `t` as a `DLoc` element. -/
noncomputable def BGW.StableTrees.reversedAt (t : ℝ≥0) (f : DLoc) : DLoc :=
  if h : IsCadlag (reversedPath t f) then (⟨reversedPath t f, h⟩ : { f : ℝ≥0 → ℝ // IsCadlag f }) else DLoc.zero
/-- The height `H_t`: the supremum local time of the time-reversed process at `t`. -/
noncomputable def BGW.StableTrees.height (θ : ℝ) (f : DLoc) (t : ℝ≥0) : ℝ := supLocalTime θ (reversedAt t f) t
theorem BGW.StableTrees.IsUniversalHeightSeq._proof_1 : @OuterMeasureClass (@Measure Real (@MeasureSpace.toMeasurableSpace Real Real.measureSpace)) Real (@Measure.instFunLike Real
  (@MeasureSpace.toMeasurableSpace Real Real.measureSpace)) := by sorry
/-- A positive sequence decreasing to `0` along which the height approximations converge a.s. under `P`, `N`, `N(·|ζ=1)`. -/
noncomputable def BGW.StableTrees.IsUniversalHeightSeq (θ : ℝ) (ε : ℕ → ℝ) : Prop :=
  (∀ (k : ℕ), (0 : ℝ) < ε k) ∧ StrictAnti ε ∧ Tendsto ε atTop (𝓝 (0 : ℝ)) ∧
    (∀ (q : ℚ), (0 : ℚ) ≤ q →
      ∀ᵐ (f : DLoc) ∂(↑(stableLocalLaw θ) : Measure DLoc),
        Tendsto (fun (k : ℕ) => heightApprox (ε k) f (↑q : ℝ).toNNReal) atTop (𝓝 (height θ f (↑q : ℝ).toNNReal))) ∧
    (∀ (q : ℚ), (0 : ℚ) < q →
      ∀ᵐ (e : Excursion) ∂(excursionMeasure θ).restrict {e : Excursion | (↑q : ℝ).toNNReal < e.lifetime},
        ∃ (L : ℝ), Tendsto (fun (k : ℕ) => heightApprox (ε k) e.path (↑q : ℝ).toNNReal) atTop (𝓝 L)) ∧
    (∀ (q : ℚ), (0 : ℚ) < q → q < (1 : ℚ) →
      ∀ᵐ (e : Excursion) ∂(↑(unitExcursionLaw θ) : Measure Excursion),
        ∃ (L : ℝ), Tendsto (fun (k : ℕ) => heightApprox (ε k) e.path (↑q : ℝ).toNNReal) atTop (𝓝 L)) ∧
    (∀ (S : ℝ≥0),
      forallRealAE[BGW.StableTrees.IsUniversalHeightSeq._proof_1] s in volume.restrict (Ioo (0 : ℝ) (↑S : ℝ)),
        ∀ᵐ (f : DLoc) ∂(↑(stableLocalLaw θ) : Measure DLoc),
          Tendsto (fun (k : ℕ) => heightApprox (ε k) f s.toNNReal) atTop (𝓝 (height θ f s.toNNReal))) ∧
    (∀ (S : ℝ≥0),
      forallRealAE[BGW.StableTrees.IsUniversalHeightSeq._proof_1] s in volume.restrict (Ioo (0 : ℝ) (↑S : ℝ)),
        ∀ᵐ (e : Excursion) ∂(excursionMeasure θ).restrict {e : Excursion | s.toNNReal < e.lifetime},
          ∃ (L : ℝ), Tendsto (fun (k : ℕ) => heightApprox (ε k) e.path s.toNNReal) atTop (𝓝 L)) ∧
    forallRealAE[BGW.StableTrees.IsUniversalHeightSeq._proof_1] s in volume.restrict (Ioo (0 : ℝ) (1 : ℝ)),
      ∀ᵐ (e : Excursion) ∂(↑(unitExcursionLaw θ) : Measure Excursion),
        ∃ (L : ℝ), Tendsto (fun (k : ℕ) => heightApprox (ε k) e.path s.toNNReal) atTop (𝓝 L)
/-- The chosen universal sequence (junk `1/(k+1)` only if none exists). -/
noncomputable def BGW.StableTrees.heightEps (θ : ℝ) : ℕ → ℝ :=
  if h : ∃ (ε : ℕ → ℝ), IsUniversalHeightSeq θ ε then Classical.choose h
  else fun (k : ℕ) => (1 : ℝ) / ((↑k : ℝ) + (1 : ℝ))
/-- The height read along the universal sequence (a real limsup). -/
noncomputable def BGW.StableTrees.heightUniv (θ : ℝ) (f : DLoc) (t : ℝ≥0) : ℝ := limsup (fun (k : ℕ) => heightApprox (heightEps θ k) f t) atTop
theorem BGW.StableTrees.IsExcursionHeightVersion._proof_1 : @OuterMeasureClass (@Measure Real (@MeasureSpace.toMeasurableSpace Real Real.measureSpace)) Real (@Measure.instFunLike Real
  (@MeasureSpace.toMeasurableSpace Real Real.measureSpace)) := by sorry
/-- `g` vanishes at `0` and after `ζ(e)`, and agrees with `heightUniv θ e.path` at almost every age in `(0, ζ(e))`. -/
noncomputable def BGW.StableTrees.IsExcursionHeightVersion (θ : ℝ) (e : Excursion) (g : C(ℝ≥0, ℝ)) : Prop :=
  (g : ℝ≥0 → ℝ) (0 : ℝ≥0) = (0 : ℝ) ∧
    (∀ (t : ℝ≥0), e.lifetime ≤ t → (g : ℝ≥0 → ℝ) t = (0 : ℝ)) ∧
      forallRealAE[BGW.StableTrees.IsExcursionHeightVersion._proof_1] s in volume.restrict (Ioo (0 : ℝ) (↑e.lifetime : ℝ)), (g : ℝ≥0 → ℝ) s.toNNReal = heightUniv θ e.path s.toNNReal
/-- The height process `H` of the excursion `e`: its continuous height version if one exists, `0` otherwise. -/
noncomputable def BGW.StableTrees.excursionHeight (θ : ℝ) (e : Excursion) : C(ℝ≥0, ℝ) :=
  if h : ∃ (g : C(ℝ≥0, ℝ)), IsExcursionHeightVersion θ e g then Classical.choose h else (0 : C(ℝ≥0, ℝ))
/-- The excursion/height pair `(X, H)` on `[0,T]` of the same excursion. -/
noncomputable def BGW.StableTrees.excursionPair (θ : ℝ) (T : ℝ≥0) (e : Excursion) : D (↑T : ℝ) ℝ × C((↑(Icc (0 : ℝ) (↑T : ℝ)) : Type), ℝ) :=
  (excursionRestrict T e, heightRestrict T (excursionHeight θ e))
/-- The law of `(X_t, H_t)_{0 ≤ t ≤ 1}` under `N(· | ζ = 1)`, on `D([0,1], ℝ) × C([0,1], ℝ)`. -/
noncomputable def BGW.StableTrees.excLaw (θ : ℝ) : ProbabilityMeasure (D (1 : ℝ) ℝ × C((↑(Icc (0 : ℝ) (1 : ℝ)) : Type), ℝ)) :=
  (unitExcursionLaw θ).map (excursionPair θ (1 : ℝ≥0))
/-- The law of `(X_t, H_t)_{0 ≤ t ≤ T}` under `N(· | ζ > 1)`, on `D([0,T], ℝ) × C([0,T], ℝ)`. -/
noncomputable def BGW.StableTrees.tailExcLaw (θ : ℝ) (T : ℝ≥0) :
    ProbabilityMeasure (D (T : ℝ) ℝ × C(Set.Icc (0 : ℝ) T, ℝ)) :=
  (tailExcursionLaw θ).map (excursionPair θ T)
theorem BGW.StableTrees.restrictPair._proof_1 {a T : ℝ≥0} : a ≤ T → (a : ℝ) ≤ (T : ℝ) := by sorry
theorem BGW.StableTrees.restrictPair._proof_2 {a T : ℝ≥0} : a ≤ T → Set.Icc (0 : ℝ) a ⊆ Set.Icc (0 : ℝ) T := by sorry
theorem BGW.StableTrees.restrictPair._proof_3 {a T : ℝ≥0} (h : a ≤ T) :
    Continuous (Set.inclusion (restrictPair._proof_2 h)) := by sorry
/-- Restriction of a pair on `[0,T]` to `[0,a]`, for `a ≤ T`. -/
noncomputable def BGW.StableTrees.restrictPair {a T : ℝ≥0} (h : a ≤ T) (z : D (T : ℝ) ℝ × C(Set.Icc (0 : ℝ) T, ℝ)) :
    D (a : ℝ) ℝ × C(Set.Icc (0 : ℝ) a, ℝ) :=
  (Skorokhod.restrict (restrictPair._proof_1 h) z.1,
    z.2.comp ⟨Set.inclusion (restrictPair._proof_2 h), restrictPair._proof_3 h⟩)
theorem BGW.StableTrees.evalEnd._proof_1 (a : ℝ≥0) : (0 : ℝ) ≤ᵣ (a : ℝ) ∧ (a : ℝ) ≤ᵣ (a : ℝ) := by sorry
/-- Endpoint coordinate `x_a` of a path on `[0,a]`. -/
noncomputable def BGW.StableTrees.evalEnd (a : ℝ≥0) (x : D (a : ℝ) ℝ) : ℝ :=
  (x : Set.Icc (0 : ℝ) a → ℝ) ⟨a, evalEnd._proof_1 a⟩

/-! ## The paper's discrete objects -/
namespace DuquesneTheorem
/-- The increments of the Łukasiewicz path of `τ`: `k_{u(i)}(τ) - 1` for `i < ζ(τ)`, then `+1` at `i = ζ(τ)` (so that
`W_k = 0` for `k > ζ(τ)`), then `0`. -/
noncomputable def paperIncrementSeq (τ : LocallyFinite.Tree) : ℕ → ℝ := fun i =>
  if i < (PathTail.treeIncrements τ).length then ((PathTail.treeIncrements τ).getD i 0 : ℤ)
  else if i = (PathTail.treeIncrements τ).length then 1 else 0
/-- The rescaled Łukasiewicz path `(W_{⌊nt⌋}(τ) / B_n)_{0 ≤ t ≤ T}`, with `W_k(τ) = 0` for `k > ζ(τ)`. -/
noncomputable def paperLukasiewiczPath (B : ℕ → ℝ) (n : ℕ) (T : ℝ≥0) (τ : LocallyFinite.Tree) :
    Skorokhod.D (T : ℝ) ℝ :=
  Skorokhod.realStepPath T n (B n) (paperIncrementSeq τ)
/-- The law of `((W_{⌊nt⌋}(t_n) / B_n, (B_n/n) H_{nt}(t_n)))_{0 ≤ t ≤ T}` for `t_n` of law `P_μ(· | ζ ≥ n)`. -/
noncomputable def tailWalkHeightLaw (μ : PMF ℕ) (B : ℕ → ℝ) (n : ℕ) (T : ℝ≥0) :
    ProbabilityMeasure (Skorokhod.D (T : ℝ) ℝ × C(Set.Icc (0 : ℝ) T, ℝ)) :=
  (DiscreteForest.tailTreeLaw μ n).map fun τ =>
    (paperLukasiewiczPath B n T τ, TailPair.treeHeightPath B n T τ)
/-- The law of `((B_n/n) H_{nt}(t_n))_{0 ≤ t ≤ a}` for `t_n` of law `P_μ(· | ζ = n)`. -/
noncomputable def exactHeightLaw (μ : PMF ℕ) (B : ℕ → ℝ) (n : ℕ) (a : ℝ≥0) :
    ProbabilityMeasure C(Set.Icc (0 : ℝ) a, ℝ) :=
  (DiscreteForest.exactTreeLaw μ n).map (TailPair.treeHeightPath B n a)
/-- The law of `((B_n/n) H_{nt}(t_n), (B_n/n) C_{2nt}(t_n))_{0 ≤ t ≤ 1}` for `t_n` of law `P_μ(· | ζ = n)`. -/
noncomputable def exactHeightContourLaw (μ : PMF ℕ) (B : ℕ → ℝ) (n : ℕ) :
    ProbabilityMeasure (C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ)) :=
  (DiscreteForest.exactTreeLaw μ n).map (ExactContour.heightContourPath B n)
/-- The law of `(H_t)_{0 ≤ t ≤ a}` under `N(· | ζ = 1)`. -/
noncomputable def excHeightPrefixLaw (θ : ℝ) (a : ℝ≥0) (ha : a ≤ 1) :
    ProbabilityMeasure C(Set.Icc (0 : ℝ) a, ℝ) :=
  (excLaw θ).map fun p => (restrictPair (T := 1) ha p).2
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

/-! ## Key statements -/
variable {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
/-- **Theorem 1** (local limit theorem). Let `1 < θ ≤ 2`, `μ` critical, `Y` the walk on `ℤ` with jump law
`ν(k) = μ(k + 1)` (so `Y_1 ≥ -1`, `E[Y_1] = 0`), `ν` in the domain of attraction of a stable law of index `θ` (`Y_n / b_n → X_1` for
some `b_n` positive for `n` large) and `Y_1` non-lattice. Then (i) there is a non-decreasing positive
`(a_n)` with `Y_n / a_n → X_1`; for every such sequence, (ii) `sup_{k ∈ ℤ} |a_n P(Y_n = k) - p_1(k / a_n)| → 0`
and (iii) `a_n = n^{1/θ} l(n)` for `n ≥ 1`, `l` slowly varying (`IsSlowlyVarying`). -/
theorem theorem1 (hθ : 1 < θ ∧ θ ≤ 2) (hc : ∑' k : ℕ, (k : ℝ≥0∞) * μ k = 1)
    (hDA : ∃ b : ℕ → ℝ, IsNorming μ θ b) (hnl : ¬ IsLatticeSet (stepSupport μ)) :
    (∃ a : ℕ → ℝ, Monotone a ∧ (∀ n, 1 ≤ n → 0 < a n) ∧ IsNorming μ θ a) ∧
    (∀ a : ℕ → ℝ, Monotone a → (∀ n, 1 ≤ n → 0 < a n) → IsNorming μ θ a →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k : ℤ,
        |a n * walkProb μ n k - Scalar.stableDensity θ (k / a n)| ≤ ε) ∧
    (∀ a : ℕ → ℝ, Monotone a → (∀ n, 1 ≤ n → 0 < a n) → IsNorming μ θ a →
      ∃ l : ℝ → ℝ, IsSlowlyVarying l ∧ ∀ n : ℕ, 1 ≤ n → a n = (n : ℝ) ^ (1 / θ) * l n) := by sorry
/-- **Lemma 2** (Le Gall & Miermont). Under `MainAssumptions`, for `a ∈ (0, 1)`, `n ≥ 1` with `P(ζ_1 = n) > 0`
(added: the paper's conditioning needs it) and bounded
nonnegative `f` on `ℤ^{⌊an⌋+1}`, `E[f(W_0, …, W_{⌊an⌋}) | ζ_1 = n]` equals
`E[f(W_0, …, W_{⌊an⌋}) (φ_{n-⌊an⌋}(W_{⌊an⌋}+1) / φ_n(1)) / (φ*_{n-⌊an⌋}(W_{⌊an⌋}+1) / φ*_n(1)) | ζ_1 ≥ n]`. -/
theorem lemma2 (hμ : MainAssumptions μ θ) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ}
    (hn : 1 ≤ n) (hpos : phi μ n 1 ≠ 0) (f : (Fin (⌊a * n⌋₊ + 1) → ℤ) → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hfb : ∃ C, ∀ x, f x ≤ C) :
    ∫ ω, f (walkPrefix ⌊a * n⌋₊ ω) ∂(jumpSeqLaw μ)[|{ω | hittingTime 1 ω = n}] =
      ∫ ω, f (walkPrefix ⌊a * n⌋₊ ω) *
          ((phi μ (n - ⌊a * n⌋₊) (walk ω ⌊a * n⌋₊ + 1) / phi μ n 1) /
            (phiStar μ (n - ⌊a * n⌋₊) (walk ω ⌊a * n⌋₊ + 1) / phiStar μ n 1))
        ∂(jumpSeqLaw μ)[|{ω | (n : ℕ∞) ≤ hittingTime 1 ω}] := by sorry
/-- **Proposition 6.** For `1 < θ ≤ 2`, `a ∈ (0, 1)`, `x > 0`, let `Γ_a(x) = θ q_{1-a}(x) / ∫_{1-a}^∞ q_s(x) ds`.
For every bounded measurable `G ≥ 0` on `D[0,a] × C[0,a]` (paper: `D([0,a], ℝ²)`) of `((X_t), (H_t))_{0 ≤ t ≤ a}`,
`N(G · Γ_a(X_a) | ζ > 1) = N(G | ζ = 1)`. -/
theorem proposition6 (hθ : 1 < θ ∧ θ ≤ 2) {a : ℝ≥0} (ha : a ∈ Set.Ioo (0 : ℝ≥0) 1)
    (G : Skorokhod.D (a : ℝ) ℝ × C(Set.Icc (0 : ℝ) a, ℝ) → ℝ) (hG : Measurable G)
    (hG0 : ∀ z, 0 ≤ G z) (hGb : ∃ C, ∀ z, G z ≤ C) :
    ∫ z, G (restrictPair (T := 1) ha.2.le z) *
        gammaA θ a (evalEnd a (restrictPair (T := 1) ha.2.le z).1) ∂(tailExcLaw θ 1) =
      ∫ z : Skorokhod.D 1 ℝ × C(Set.Icc (0 : ℝ) 1, ℝ), G (restrictPair (T := 1) ha.2.le z)
        ∂(excLaw θ : Measure (Skorokhod.D 1 ℝ × C(Set.Icc (0 : ℝ) 1, ℝ))) := by sorry
/-- **Theorem 2** (Duquesne & Le Gall). Under `MainAssumptions`, for any norming `B`, every `T > 0` and `t_n` of law
`P_μ(· | ζ ≥ n)`, in `D[0,T] × C[0,T]`,
`((W_{⌊nt⌋}(t_n) / B_n, (B_n/n) H_{nt}(t_n)))_{0 ≤ t ≤ T}` converges in distribution to
`(X_t, H_t)_{0 ≤ t ≤ T}` under `N(· | ζ > 1)`. -/
theorem theorem2 (hμ : MainAssumptions μ θ) (hB : IsNorming μ θ B) {T : ℝ≥0} (hT : 0 < T) :
    Tendsto (fun n => tailWalkHeightLaw μ B n T) atTop (𝓝 (tailExcLaw θ T)) := by sorry
/-- **Lemma 3.** Under `MainAssumptions`, for any norming `B`, fix `α > 0` (sups stated as: for every `ε`, eventually
in `n`, for all `k`). (i) `sup_{1 ≤ k ≤ α B_n} |n φ_n(k) - q_1(k / B_n)| → 0`;
(ii) `sup_{1 ≤ k ≤ α B_n} |φ*_n(k) - ∫_1^∞ q_s(k / B_n) ds| → 0`. -/
theorem lemma3 (hμ : MainAssumptions μ θ) (hB : IsNorming μ θ B) {α : ℝ} (hα : 0 < α) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ α * B n →
      |n * phi μ n k - qKernel θ 1 (k / B n)| ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ α * B n →
      |phiStar μ n k - sizeTailKernel θ 1 (k / B n)| ≤ ε) := by sorry
/-- **Lemma 4.** Under `MainAssumptions`, for any norming `B`, fix `a ∈ (0, 1)` and let `t_n` have law `P_μ(· | ζ = n)`. Then
`((B_n/n) H_{nt}(t_n))_{0 ≤ t ≤ a}` converges in distribution in `C([0,a], ℝ)` to
`(H_t)_{0 ≤ t ≤ a}` under `N(· | ζ = 1)`. -/
theorem lemma4 (hμ : MainAssumptions μ θ) (hB : IsNorming μ θ B) {a : ℝ≥0}
    (ha : a ∈ Set.Ioo (0 : ℝ≥0) 1) :
    Tendsto (fun n => exactHeightLaw μ B n a) atTop (𝓝 (excHeightPrefixLaw θ a ha.2.le)) := by sorry
/-- **Theorem 3** (Duquesne). Under `MainAssumptions`, for any norming `B`: `P_μ(ζ = n) > 0` for `n` large (added:
the conditioned law is a junk Dirac otherwise) and, for `t_n` of law `P_μ(· | ζ = n)`, in `C[0,1] × C[0,1]`,
`((B_n/n) H_{nt}(t_n), (B_n/n) C_{2nt}(t_n))_{0 ≤ t ≤ 1}` converges in distribution to
`(H_t, H_t)_{0 ≤ t ≤ 1}` under `N(· | ζ = 1)`. -/
theorem theorem3 (hμ : MainAssumptions μ θ) (hB : IsNorming μ θ B) :
    (∀ᶠ n in atTop, Admissible μ n) ∧
      Tendsto (fun n => exactHeightContourLaw μ B n) atTop
        (𝓝 ((excLaw θ).map fun p => (p.2, p.2))) := by sorry
end DuquesneTheorem
/-! ## Objects of the other statements -/
/-- The branching property of a Galton–Watson law with offspring law `offspringLaw`: the root has the offspring law and,
given its count `k` (when `μ {degree = k} ≠ 0`), the children are `k` independent copies of the law itself. -/
def BGW.LocallyFinite.IsBienayme (μ : Measure Tree) (offspringLaw : Measure ℕ) : Prop :=
  μ.map degree = offspringLaw ∧
    ∀ k : ℕ, μ {T | degree T = k} ≠ 0 →
      (ProbabilityTheory.cond μ {T | degree T = k}).map
        (fun T (i : Fin k) => child T (i.val + 1)) = Measure.pi (fun _ : Fin k => μ)
/-- The Łukasiewicz path `(W_0(τ), …, W_{ζ(τ)}(τ))` of a tree, from the partial sums of its DFS increments. -/
noncomputable def BGW.StableTrees.DiscreteForest.treeLukasiewiczPath (τ : BGW.LocallyFinite.Tree) : List ℤ :=
  (List.range ((PathTail.treeIncrements τ).length + 1)).map
    (fun k => ((PathTail.treeIncrements τ).take k).sum)
/-- The path `(W_0, W_1, …, W_{ζ_1})` of the walk stopped at its first hit of `-1`; `[]` if `W` never hits `-1`. -/
noncomputable def DuquesneTheorem.walkUntilHit (ω : ℕ → ℤ) : List ℤ :=
  if DuquesneTheorem.hittingTime 1 ω = ⊤ then [] else
    (List.range ((DuquesneTheorem.hittingTime 1 ω).toNat + 1)).map (DuquesneTheorem.walk ω)
/-- The law of the passage time `T(x) = inf{t : X_t < -x}` under the stable law, as a measure on `ℝ`. -/
noncomputable def BGW.StableTrees.passageLaw (θ : ℝ) (x : ℝ≥0) : Measure ℝ :=
  Measure.map (fun f : DLoc => ((passageTime x f : ℝ≥0) : ℝ)) (stableLocalLaw θ : Measure DLoc)
/-- The value `e_t` of an excursion as an element of `ℝ≥0`. -/
noncomputable def BGW.StableTrees.Excursion.valueNN (e : Excursion) (t : ℝ≥0) : ℝ≥0 := (e.path.1 t).toNNReal
/-- Stop a path at an extended time: `⊤` leaves it unchanged, `↑a` is `stopLoc a`. -/
noncomputable def BGW.StableTrees.stopLocAt : WithTop ℝ≥0 → DLoc → DLoc
  | ⊤, f => f
  | (a : ℝ≥0), f => stopLoc a f
theorem BGW.StableTrees.killedPath._proof_1 (y : ℝ≥0) (f : DLoc) :
    IsCadlag ((fun z : ℝ => (y : ℝ) + z) ∘ (stopLocAt (firstPassageBelow y f) f).1) := by sorry
/-- The killed path started at `y`: `s ↦ y + X_{s ∧ T_y}`, `T_y` the first passage below `-y`. -/
noncomputable def BGW.StableTrees.killedPath (y : ℝ≥0) (f : DLoc) : DLoc :=
  ⟨fun s => (y : ℝ) + (stopLocAt (firstPassageBelow y f) f).1 s, killedPath._proof_1 y f⟩
theorem BGW.StableTrees.futureFrom._proof_1 (t : ℝ≥0) (e : Excursion) :
    IsCadlag ((fun z : ℝ => e.path.1 t + z) ∘ (DLoc.shift t e.path).1) := by sorry
/-- The future of an excursion after age `t`: `s ↦ e(t + s)`. -/
noncomputable def BGW.StableTrees.futureFrom (t : ℝ≥0) (e : Excursion) : DLoc :=
  ⟨fun s => e.path.1 t + (DLoc.shift t e.path).1 s, futureFrom._proof_1 t e⟩
/-- The killed stable kernel `y ↦` law of `killedPath y` (the stable process from `y`, stopped upon hitting `0`). -/
noncomputable def BGW.StableTrees.killedStableKernel (θ : ℝ) : Kernel ℝ≥0 DLoc :=
  Kernel.map (Kernel.prod (Kernel.deterministic (id : ℝ≥0 → ℝ≥0) measurable_id)
    (Kernel.const ℝ≥0 (stableLocalLaw θ : Measure DLoc)))
    (fun p : ℝ≥0 × DLoc => killedPath p.1 p.2)
/-! ## Other statements -/
namespace DuquesneTheorem
variable {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
/-- **Definition 2.** For a probability measure `ρ` on `ℕ` with mean at most `1` and `ρ(1) < 1`, the Galton–Watson
law has the branching property, is the only probability measure (on locally finite trees) with this property, and is
carried by finite trees, the paper's carrier. -/
theorem definition2 (ρ : PMF ℕ) (hm : ∑' k : ℕ, (k : ℝ≥0∞) * ρ k ≤ 1) (h1 : ρ 1 < 1) :
    LocallyFinite.IsBienayme (LocallyFinite.bienaymeLaw ρ.toMeasure) ρ.toMeasure ∧
      (∀ P : Measure LocallyFinite.Tree, IsProbabilityMeasure P →
        LocallyFinite.IsBienayme P ρ.toMeasure → P = LocallyFinite.bienaymeLaw ρ.toMeasure) ∧
      ∀ᵐ τ ∂(LocallyFinite.bienaymeLaw ρ.toMeasure), LocallyFinite.FiniteVertices τ := by sorry
/-- **Proposition 1.** `(W_0, W_1, …, W_{ζ_1})` has the law of the Łukasiewicz path `(W_0(τ), …, W_{ζ(τ)}(τ))` of a
`GW_μ` tree `τ` (compared on each finite list of integers); in particular `ζ(τ)` has the law of `ζ_1`. -/
theorem proposition1 (hμ : MainAssumptions μ θ) :
    (∀ l : List ℤ, (jumpSeqLaw μ).real {ω | hittingTime 1 ω ≠ ⊤ ∧ walkUntilHit ω = l} =
        (LocallyFinite.bienaymeLaw μ.toMeasure).real
          {τ | LocallyFinite.FiniteVertices τ ∧ DiscreteForest.treeLukasiewiczPath τ = l}) ∧
      ∀ n : ℕ, (jumpSeqLaw μ).real {ω | hittingTime 1 ω = n} =
        (LocallyFinite.bienaymeLaw μ.toMeasure).real (LocallyFinite.sizeEvent n) := by sorry
/-- **Proposition 2** (Kemperman's formula). For `1 ≤ j ≤ n`, `P(ζ_j = n) = (j / n) P(W_n = -j)`. -/
theorem proposition2 (hμ : MainAssumptions μ θ) {j n : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    phi μ n j = j / n * (jumpSeqLaw μ).real {ω | walk ω n = -(j : ℤ)} := by sorry
/-- **Proposition 3** (Potter bounds). For `ε > 0` and `L` slowly varying (`IsSlowlyVarying`, measurable), there are `C > 1` and `N` with
`C⁻¹ x^{-ε} ≤ L(nx)/L(n) ≤ C x^ε` for every integer `n ≥ N` and every `x ≥ 1`. -/
theorem proposition3 {ε : ℝ} (hε : 0 < ε) {L : ℝ → ℝ} (hL : IsSlowlyVarying L) :
    ∃ C : ℝ, 1 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x : ℝ, 1 ≤ x →
      C⁻¹ * x ^ (-ε) ≤ L (n * x) / L n ∧ L (n * x) / L n ≤ C * x ^ ε := by sorry
/-- **Remark 1.** Under the standing assumptions, the jump law `ν` of `W` is non-lattice. -/
theorem remark1 (hμ : MainAssumptions μ θ) : ¬ IsLatticeSet (stepSupport μ) := by sorry
/-- **Lemma 1.** Under `MainAssumptions`, for any norming `B_n` (paper: `n^{1/θ+1} h(n) = n B_n`): (i) `P_μ(ζ(τ) = n) ∼ p_1(0) / (n B_n)`;
(ii) `P_μ(ζ(τ) ≥ n) ∼ θ p_1(0) / B_n`. -/
theorem lemma1 (hμ : MainAssumptions μ θ) (hB : IsNorming μ θ B) :
    Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (LocallyFinite.bienaymeLaw μ.toMeasure).real (LocallyFinite.sizeEvent n))
        (fun n : ℕ => Scalar.stableDensity θ 0 / (n * B n)) ∧
      Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (LocallyFinite.bienaymeLaw μ.toMeasure).real (Attraction.sizeGeEvent n))
        (fun n : ℕ => θ * Scalar.stableDensity θ 0 / B n) := by sorry
/-- **Proposition 4** (Markov property under `N( · | ζ > t)`). For `t > 0` and nonnegative measurable `F` of the past
`(X_s)_{s ≤ t}` and `G` of the future, `N(1_{ζ>t} F G((X_{t+s})_s)) = N(1_{ζ>t} F K_{X_t} G)`, where `K_y` is the law of
the stable process started from `y` and stopped upon hitting `0` (kernel form of the Markov property). -/
theorem proposition4 (hθ : 1 < θ ∧ θ ≤ 2) (t : ℝ≥0) (ht : 0 < t)
    (F : Skorokhod.D (t : ℝ) ℝ → ℝ≥0∞) (hF : Measurable F)
    (G : Skorokhod.DLoc → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ e in {e : Excursion | t < e.lifetime},
        F (excursionRestrict t e) * G (futureFrom t e) ∂(excursionMeasure θ)) =
      ∫⁻ e in {e : Excursion | t < e.lifetime},
        F (excursionRestrict t e) *
          (∫⁻ f, G f ∂(killedStableKernel θ (e.valueNN t))) ∂(excursionMeasure θ) := by sorry
/-- **Proposition 5.** For `x > 0`, `T(x) = inf{t ≥ 0 : X_t < -x}` is almost surely finite and has density
`q_t(x) = (x/t) p_t(-x)` on `t > 0`. -/
theorem proposition5 (hθ : 1 < θ ∧ θ ≤ 2) (x : ℝ≥0) (hx : 0 < x) :
    passageLaw θ x = volume.withDensity
      (fun s => ENNReal.ofReal (if 0 < s then qKernel θ s x else 0)) := by sorry
/-- **Remark 3** (supercritical case only; the subcritical sentences are not formalized). A `μ` with mean in
`(1, ∞]`, aperiodic and (added) `μ(0) > 0` has a critical `μ'(k) = c s^k μ(k)`, `s ∈ (0, 1)`,
satisfying the standing assumptions with `θ = 2` and with the same conditioned trees `P_{μ'}(· | ζ = n) = P_μ(· | ζ = n)` for every `n`;
consequently Theorem 3 holds for `μ`, with `θ = 2` and a norming sequence of `μ'`. -/
theorem remark3 (hsup : 1 < ∑' k : ℕ, (k : ℝ≥0∞) * μ k) (h0 : μ 0 ≠ 0)
    (hap : AddSubgroup.closure (((↑) : ℕ → ℤ) '' {j : ℕ | μ j ≠ 0}) = ⊤) :
    ∃ μ' : PMF ℕ, (∃ s : ℝ≥0, 0 < s ∧ s < 1 ∧ ∃ c : ℝ≥0∞, ∀ k, μ' k = c * (s : ℝ≥0∞) ^ k * μ k) ∧
      MainAssumptions μ' 2 ∧
      (∀ n, DiscreteForest.exactTreeLaw μ' n = DiscreteForest.exactTreeLaw μ n) ∧
      ∃ B : ℕ → ℝ, IsNorming μ' 2 B ∧ (∀ᶠ n in atTop, Admissible μ n) ∧
        Tendsto (fun n => exactHeightContourLaw μ B n) atTop
          (𝓝 ((excLaw 2).map fun p => (p.2, p.2))) := by sorry
/-- **Sanity check** (not a result of the paper): the standing assumptions are satisfiable, by the geometric law
`μ(k) = 2^{-(k+1)}` with `θ = 2`. -/
theorem mainAssumptions_witness :
    ∃ μ : PMF ℕ, (∀ k, μ k = (1 / 2 : ℝ≥0∞) ^ (k + 1)) ∧ MainAssumptions μ 2 := by sorry
end DuquesneTheorem
