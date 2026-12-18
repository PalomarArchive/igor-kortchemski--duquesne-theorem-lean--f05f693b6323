# Formalization report

## Purpose and scope

This report records how far the Lean formalization covers the numbered results of the paper, and
where the formal statements or arguments differ from the written ones in substance. It is written
for a reader who wants to know what is proved, in what form, and how strongly that is checked. It
does not log every Lean edit.

- **Paper and version:** Igor Kortchemski, *A simple proof of Duquesne's theorem on contour
  processes of conditioned Galton–Watson trees*, arXiv:1109.4138v3. The arXiv e-print (SHA-256
  `cffd88eaf74415b74797d54dcd106cb96d21dd4f54a7358ccfb6e49067a55088`) and the arXiv PDF
  (SHA-256 `86dfe68f05a856902914d8fa173f7994f9f6d2b28c94508ea2ab0864bfc889e6`) were both read.
  Statements were checked against the TeX source.
- **Publication status:** published in *Séminaire de Probabilités XLV*, Lecture Notes in Math.
  2078, Springer (2013), 537–558. The numbering of the published version was not compared with
  arXiv v3. Locations below are those of arXiv v3: section, and page of the arXiv PDF.
- **Declared formalization scope:** the author's decision. In scope is every numbered result of
  arXiv v3 that asserts something: Theorems 1–3, Lemmas 1–4, Propositions 1–6, Remarks 1–3 (their
  precise mathematical claims), and the existence and uniqueness claim contained in Definition 2.
  That makes 17 results. Definitions 1, 3 and 4 (plane trees, the codings, lattice sets) are
  encodings and assert nothing. The commentary sentences of the remarks (for example, the
  subcritical case mentioned in Remark 3) are not formalized. The repository also proves
  `mainAssumptions_witness`, which shows that the standing assumptions are satisfiable; it is a
  sanity check, not a result of the paper.
- **Lean repository and revision:**
  [`igor-kortchemski/duquesne-theorem-lean`](https://github.com/igor-kortchemski/duquesne-theorem-lean)
  on GitHub. CI and the Palomar full preflight below ran on commit `14c6d6f`
  (`14c6d6f84a002a4a804972f4564b626fb56809c4`); later commits change documentation only. The local
  Comparator run below was made on this repository's first commit, `bbcbd72`
  (`bbcbd72c3ca5f3d32275cf57c066807b0c84aafb`). The freeze and axiom checks and the audits were
  made on development commit `5d1a604`, whose Lean code differs from it only in module comments.
- **Lean/Mathlib versions:** Lean `v4.35.0`; Mathlib `v4.35.0`
  (`56a005855ea17e0b0958f73ec801ae140b0a1679`); random-trees-lean `v1.0.1`
  (`3fe0ebb65a83f140bcdc288df6a00d659476cba3`), imported as the Lake package `bgw` with root
  namespace `BGW`.

**Outcome.** All 17 in-scope results are proved in Lean, together with the satisfiability check.
No `sorry` and no custom axiom is used outside `Challenge.lean`; the axioms are the standard
`propext`, `Classical.choice` and `Quot.sound`. Remark 3 is proved in corrected form, because the
printed statement fails when `μ(0) = 0`. Theorem 1 is stated for the standard domain of
attraction, which the paper's assumption (ii) describes incorrectly. Lemma 2 carries the
hypothesis `P(ζ_1 = n) > 0` that its conditioning needs. The author ratified the statements of
all 17 results before proof work (see "Statement preservation").

## Result correspondence

Every row has **Coverage: Complete**: a proved Lean theorem with the paper's mathematical content,
or a stronger one that specializes to it as the note explains. The **Form** column reads as
follows:

- **Exact:** same content, up to the representation choices listed in "Definitions and modelling
  choices".
- **Stronger:** Lean proves more, and the paper's statement is a checked special case.
- **Corrected:** the printed statement is false or ill-posed, and Lean proves a corrected form
  (see "Substantive differences").

All declarations are in the namespace `DuquesneTheorem`. "Main" means
`DuquesneTheorem/Statements.lean`, "Other" means `DuquesneTheorem/OtherStatements.lean`, and
helper lemmas live in `DuquesneTheorem/Proofs/<Name>.lean`. Library names are given relative to
`BGW` or `BGW.StableTrees`.

| # | Paper result | Location (arXiv v3) | Lean declaration | Module | Form | Proof correspondence | Note |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | Definition 2 (existence and uniqueness of `P_ρ`) | §1.1, p. 4 | `definition2` | Other | Stronger | Library: `LocallyFinite.exists_unique_bienaymeLaw`, `LocallyFinite.ae_finiteVertices_bienaymeLaw` | Adds that `P_ρ` is carried by finite trees. |
| 2 | Proposition 1 | §1.2, p. 5 | `proposition1` | Other; `Proofs/Proposition1.lean` | Exact | Proved here, transporting the library's Łukasiewicz path of a tree (`DiscreteForest.treeLukasiewiczPath`) to the integer walk | Equality in law tested on every finite list of integers, and on every value of `ζ`. |
| 3 | Proposition 2 (Kemperman) | §1.2, p. 5 | `proposition2` | Other; `Proofs/Proposition2.lean` | Exact | Proved here from the library's forest weights (`Scalar.forestWeight_toReal_eq`) | Under the standing assumptions, as in the paper's context. |
| 4 | Proposition 3 (Potter bounds) | §1.3, p. 6 | `proposition3` | Other | Exact | Library: `Analysis.RegularVariation.SlowVariation.slow_potter_nat` | `L` measurable (see D8). |
| 5 | Remark 1 | §1.4, p. 6 | `remark1` | Other; `Proofs/Remark1.lean` | Exact | Proved here | Under the standing assumptions. |
| 6 | Theorem 1 (local limit theorem, cited) | §1.4, p. 6 | `theorem1` | Main; `Proofs/Theorem1.lean` | Exact; stronger in (ii), (iii) | Library abstract local limit theorem (`Scalar.AbstractLaw.llt_abstract`) and regular variation results | Hypothesis: a norming sequence exists (D1). (ii) and (iii) hold for every increasing positive norming sequence. |
| 7 | Lemma 1 | §1.4, p. 6 | `lemma1` | Other; `Proofs/Lemma1.lean` | Stronger | Library: `Attraction.sizeProb_asymp`, transferred to any norming sequence by convergence of types | `n^{1/θ} h(n)` is written `B_n`, for every norming `B` (D6). |
| 8 | Lemma 2 (Le Gall–Miermont, cited) | §1.5, p. 7 | `lemma2` | Main; `Proofs/Lemma2.lean` | Corrected (hypothesis) | Library tree-level prefix density (`exactTreeLaw_prefix_eq_lintegral`), transferred to the walk through its stopped excursion | Assumes `P(ζ_1 = n) > 0` (D3). The hypotheses `f ≥ 0` and `f` bounded are kept, although the proof does not use them. |
| 9 | Proposition 4 | §2.2, p. 9 | `proposition4` | Other | Exact | Library: `excursion_markov_lintegral` | Stated for nonnegative measurable functionals of the past and of the future. |
| 10 | Proposition 5 | §2.2, p. 9 | `proposition5` | Other | Exact | Library: `passageLaw_eq_qKernel` | The equality of laws also gives `T(x) < ∞` a.s. |
| 11 | Proposition 6 | §2.2, p. 9 | `proposition6` | Main | Exact | Library: `gamma_identity` | Functionals on `D([0,a], ℝ) × C([0,a], ℝ)` (D7). |
| 12 | Theorem 2 (Duquesne–Le Gall, cited) | §3.1, p. 10 | `theorem2` | Main; `Proofs/Theorem2.lean` | Stronger | Library: `TailPair.tendsto_tailPairLaw_of_attracted`; transfer to the paper's Łukasiewicz convention (uniform error at most `1/B_n`) | For every horizon `T > 0` (D4) and every norming `B`. |
| 13 | Lemma 3 | §3.2, p. 10 | `lemma3` | Main; `Proofs/Lemma3.lean` | Stronger | Library uniform local and tail limits for forests (`forestLocalLimit_uniform`), transferred to any norming sequence | For every norming `B`. |
| 14 | Lemma 4 | §3.2, p. 10 | `lemma4` | Main; `Proofs/Lemma4.lean` | Stronger | **The paper's argument**: Lemma 2, uniform approximation of the density by `Γ_a`, Theorem 2, Proposition 6, truncation and `α → ∞` (D9) | For every norming `B`. |
| 15 | Theorem 3 (Duquesne) | §3.2, p. 12 | `theorem3` | Main; `Proofs/Theorem3.lean` | Stronger | **The paper's argument**: Lemma 4, height–contour comparison, time reversal of the contour, second comparison on `[0,1]` (D9) | Also asserts `P_μ(ζ = n) > 0` for all large `n` (D5); every norming `B`. |
| 16 | Remark 2 | §3.2, p. 14 | `remark2` | Other; `Proofs/Remark2.lean` | Stronger | Library contour criterion `tendsto_rooted_laws_of_contour`, with the contour limit of Theorem 3 | Rooted measured Gromov–Hausdorff–Prokhorov topology instead of Gromov–Hausdorff (D10). Outside the Comparator Challenge. |
| 17 | Remark 3 (supercritical case) | §3.2, p. 14 | `remark3` | Other; `Proofs/Remark3.lean` | **Corrected** | Library tilting lemmas (`LocallyFinite.cond_sizeEvent_eq_of_tilt`, `LocallyFinite.bienaymeLaw_sizeEvent_ne_zero_iff_tilt`) and Theorem 3 for the tilted law | Adds `μ(0) > 0`; the limit has `θ = 2` and a norming sequence of the tilt (D2). |
| — | (not a paper result) | — | `mainAssumptions_witness` | Other; `Proofs/Witness.lean` | — | Proved here | The geometric law `μ(k) = 2^{-(k+1)}` satisfies the standing assumptions with `θ = 2`. |

The Comparator check (below) covers rows 1–15 and 17 and the satisfiability check. Remark 2 is
built and proved in the same library but left out of the Challenge, which stays within Palomar's
size limit only without the Gromov–Hausdorff–Prokhorov definitions.

### What comes from random-trees-lean and what was proved here

random-trees-lean `v1.0.1` already contains, in its own encoding, most of the probabilistic
material of the paper: the Galton–Watson law, the stable process, its excursion measure and
height process, the Duquesne–Le Gall limit under `P_μ(· | ζ ≥ n)`, the identity of
Proposition 6, and also a version of Duquesne's theorem itself
(`ExactContour.tendsto_exactHeightContourLaw`). This repository adds:

- **Paper-facing definitions and statements** (`Defs.lean`, `Statements.lean`,
  `OtherStatements.lean`): the standing assumptions, norming sequences, the paper's Łukasiewicz
  path convention, the random walk `W` with its hitting times and `φ`, `φ*`, and the laws of the
  rescaled paths.
- **A bridge** (`Proofs/Bridge.lean`) from the standing assumptions to the library's hypotheses,
  with the convergence-of-types argument that moves from the library's norming sequence to an
  arbitrary one.
- **Proofs for each result.**
  - Direct applications of a library theorem: Definition 2 and Propositions 3–6.
  - Adapters on top of library theorems: Theorems 1 and 2, Lemmas 1–3, Propositions 1 and 2,
    Remark 2 and Remark 3.
  - The paper's own argument: Lemma 4 and Theorem 3. Their proofs do not use the library's
    limit theorems for trees conditioned on their exact size (the route was checked at each
    proof re-audit). They use Lemma 2, Theorem 2 and Proposition 6 as the paper does.
  - Proved here directly: Remark 1 and the satisfiability check.

## Definitions and modelling choices

These are representation choices. They do not change what the paper states, except where a
later difference says so.

- **Trees and laws.** The Galton–Watson law `P_μ` is the library's `LocallyFinite.bienaymeLaw`
  on locally finite plane trees. `P_μ(· | ζ = n)` is `DiscreteForest.exactTreeLaw μ n` and
  `P_μ(· | ζ ≥ n)` is `DiscreteForest.tailTreeLaw μ n`. When `P_μ(ζ = n) = 0`, `exactTreeLaw`
  is the Dirac mass at the one-vertex tree; this concerns finitely many `n` only, and Theorem 3
  states that it does not occur for large `n`.
- **Codings.** As in Definition 3: the height function is interpolated linearly, with
  `H_k(τ) = 0` for `k ≥ ζ(τ)`; the contour function satisfies `C_t(τ) = 0` for
  `t ≥ 2(ζ(τ) − 1)`; the Łukasiewicz path has `W_k(τ) = 0` for `k > ζ(τ)` (`paperIncrementSeq`).
  The rescaled paths use the clocks `nt` (height), `2nt` (contour) and `⌊nt⌋` (Łukasiewicz) and
  the amplitudes `B_n/n` and `1/B_n`, as in the paper.
- **Stable objects.** `X` is the spectrally positive Lévy process with
  `E[exp(−λ X_t)] = exp(t λ^θ)`; `p_1` is the density of `X_1`, defined by Fourier inversion
  (`Scalar.stableDensity`); `q_s(x) = (x/s) p_s(−x)` (`qKernel`); `∫_r^∞ q_s(x) ds`
  (`sizeTailKernel`) and `Γ_a` (`gammaA`). The law of `(X_t, H_t)_{0 ≤ t ≤ T}` under
  `N(· | ζ > 1)` is `tailExcLaw θ T`, and under `N(· | ζ = 1)` it is `excLaw θ`, both on
  `D([0,T], ℝ) × C([0,T], ℝ)`.
- **Standing assumptions** (`MainAssumptions μ θ`): `θ ∈ (1, 2]`; `μ` critical; assumption (ii)
  as `InDomainOfAttraction`, either positive finite variance with `θ = 2`, or
  `μ([j, ∞)) = j^{−θ} L(j)` for every integer `j ≥ 1` with `L` slowly varying; `μ` aperiodic
  (the additive subgroup spanned by its support is `ℤ`).
- **Slow variation** (`IsSlowlyVarying`): `L : ℝ → ℝ` measurable, nonnegative on `[0, ∞)`,
  eventually positive, with `L(tx)/L(x) → 1` for every `t > 0`.
- **Norming sequences** (`IsNorming μ θ B`): `B_n > 0` for `n` large and `W_n/B_n → X_1` in
  distribution. The paper fixes one increasing sequence; every result that involves `B` is proved
  for every norming sequence.
- **The random walk `W`.** Its jumps form an i.i.d. sequence of law `ν(k) = μ(k + 1)`
  (`jumpSeqLaw`, an infinite product measure); `ζ_j` takes values in `ℕ∞`, with `⊤` when `W`
  never hits `−j`; `φ_p(j) = P(ζ_j = p)` and `φ*_p(j) = P(ζ_j ≥ p)`. Conditional expectations
  are integrals against Mathlib's conditional measure (normalized restriction).
- **Uniform limits** (Theorem 1 (ii), Lemma 3) are stated as "for every `ε > 0`, eventually in
  `n`, for every admissible `k`, the difference is at most `ε`".
- **Theorem 1.** The walk `Y` with jumps in `ℕ ∪ {−1}` is parametrized by the law `μ` of
  `Y_1 + 1`, which covers every such walk; "centred" is criticality of `μ`; non-lattice is
  `¬ IsLatticeSet (stepSupport μ)`.
- **Remark 2.** The tree `t_n` becomes a rooted measured compact metric space with its graph
  distance multiplied by `B_n/n` and the uniform measure on vertices (`scaledTreeSpace`). For
  `B_n ≤ 0` the distance is not rescaled; this occurs for finitely many `n` only. An infinite
  tree (a null event) is replaced by the one-vertex tree (`toPlaneTree`).

## Substantive differences

### D1: Theorem 1, hypothesis "domain of attraction"

- **Paper:** Theorem 1 assumes that the jump law is in the domain of attraction of a stable law
  of index `θ`, and assumption (ii) says that this "means" finite positive variance or a
  regularly varying tail `μ([j, ∞)) = j^{−θ} L(j)`.
- **Formalization:** `theorem1` assumes that some sequence `b` is a norming sequence, which is the
  standard meaning of the domain of attraction (and the one in item (0) of the introduction).
- **Reason:** correction. For `θ = 2`, the Gaussian domain also contains laws of infinite
  variance whose tail is not regularly varying, for example `μ(0) = 1/3`, `μ(1) = 1/2`,
  `μ(2^m) = 4^{−m}/2` (`m ≥ 1`). A first version of `theorem1` that used (ii) was rejected by a
  blind review for this reason.
- **Mathematical effect:** Theorem 1 as intended, in full generality. The other results keep (ii)
  as printed; that they extend to the whole domain of attraction follows from the paper's proofs,
  which use (ii) only through Theorem 1, but this extension is not formally verified.

### D2: Remark 3 (corrected statement)

- **Paper:** when the mean of `μ` exceeds one, `μ` can be replaced by a critical member of its
  exponential family without changing the law of `t_n`, so "the theorem holds in the
  supercritical case as well".
- **Formalization:** if the mean of `μ` is in `(1, ∞]`, `μ(0) > 0` and `μ` is aperiodic, then
  there are `s ∈ (0, 1)` and `c` with `μ'(k) = c s^k μ(k)` critical, `μ'` satisfies the standing
  assumptions with `θ = 2`, `P_{μ'}(· | ζ = n) = P_μ(· | ζ = n)` for every `n` with
  `P_μ(ζ = n) > 0`, and for some
  norming sequence `B` of `μ'`, `P_μ(ζ = n) > 0` for large `n` and Theorem 3's convergence holds
  for `μ` with `θ = 2`.
- **Reason:** correction. If `μ(0) = 0`, every member of the exponential family gives mass `0`
  to `0`, so none is critical (unless it is `δ_1`) and `t_n` is undefined. When `μ(0) > 0`, the
  tilt has exponential moments, hence finite variance, and the limit is Brownian whatever the
  tail of `μ`.
- **Size convention:** `μ` and `μ'` have the same support, so `P_μ(ζ = n) > 0` if and only if
  `P_{μ'}(ζ = n) > 0`. Sizes of probability zero can occur for small `n` (for example `n = 2`
  when `μ` gives masses `1/5`, `2/5`, `2/5` to `0`, `2`, `3`); there both `exactTreeLaw`s are the
  default Dirac mass at the one-vertex tree, so the Lean equality is stated for every `n`. The
  convergence part asserts that `P_μ(ζ = n) > 0` for all large `n`.
- **Mathematical effect:** an added hypothesis and a specified conclusion. The subcritical
  sentences of the remark are commentary and are not formalized.

### D3: Lemma 2, conditioning on a null event

- **Paper:** "for every `n ≥ 1`".
- **Formalization:** for every `n ≥ 1` with `P(ζ_1 = n) > 0`.
- **Reason:** otherwise the left side conditions on a null event and the right side divides by
  `φ_n(1) = 0`. Aperiodicity does not exclude this for small `n`: for `μ(0) = 3/5`,
  `μ(2) = μ(3) = 1/5`, `P(ζ_1 = 2) = 0`.
- **Mathematical effect:** none, since Lemma 2 is used for large `n` only, where the hypothesis
  holds by Lemma 1.

### D4: Theorem 2, time horizon

- **Paper:** the left side is indexed by `t ≥ 0` and the right side by `0 ≤ t ≤ 1`.
- **Formalization:** both sides on `[0, T]`, for every `T > 0`; `T = 1` is the paper's
  displayed range and the case used in the proof of Lemma 4.
- **Mathematical effect:** a consistent and slightly stronger statement.

### D5: Lemma 4 and Theorem 3, existence of `t_n`

The tree `t_n` exists only when `P_μ(ζ = n) > 0`, which holds for all large `n` but not
necessarily for small `n`. The limit statements are unaffected; `theorem3` asserts in addition
that `P_μ(ζ = n) > 0` for all large `n`. **Effect:** a stronger statement.

### D6: Every norming sequence

The paper fixes one increasing sequence of "positive integers" `B_n` (it should read positive
real numbers). Lean proves Lemmas 1, 3, 4, Theorems 2, 3 and Remark 2 for every norming sequence,
which includes the paper's, and Theorem 1 (ii)–(iii) for every increasing positive one. Any two
norming sequences are asymptotically equivalent (convergence of types). **Effect:** stronger.

### D7: Proposition 6, space of functionals

The paper takes `G` on `D([0,a], ℝ²)`; Lean takes `G` on `D([0,a], ℝ) × C([0,a], ℝ)`. Since `H`
is continuous, every measurable functional of the paper's pair pulls back to one of the Lean
pair. **Classification:** formalization choice. **Effect:** none.

### D8: Measurable slow variation, and finite variance forces `θ = 2`

Assumption (ii) does not write measurability of `L`; the paper requires it where slow variation
is used (§1.3), and it is part of the standard definition. Read literally, (ii) allows finite
variance with `θ < 2`, a case in which no norming sequence towards the `θ`-stable law exists;
`InDomainOfAttraction` requires `θ = 2` in the finite-variance case. **Classification:**
formalization choice, the second also a correction (item 1 of "Corrections to the paper").

### D9: Proof routes and the written arguments

- **Lemma 4** follows the paper: it restricts to a window of values of `W_{⌊bn⌋}/B_n` in a
  compact subset of `(0, ∞)`, applies the tree-level form of Lemma 2, approximates the density
  uniformly by `Γ_a`, passes to the limit with Theorem 2 and Proposition 6, and lets the window
  grow. The prefix length `b = (a+1)/2` gives room for the linear interpolation of the height.
- **Theorem 3** follows the paper: height–contour comparison on `[0, a]` from Lemma 4, time
  reversal of the contour (mirror tree, with the clock `2(n − 1)` handled explicitly), and a
  second comparison on `[0, 1]`. The passage to `[0, 1]` is by approximation `a_j → 1` with
  smallness at both ends, rather than by re-running the comparison at `a = 1`; the ingredients
  are the same.
- **Other results** are proved by applying or adapting library theorems that formalize the same
  mathematics. There, Lean verifies the statement but not the paper's written proof.
- **Paper argument checked:** for Lemma 4 and Theorem 3, yes, in the sense above. The two
  misprints in the proof of Lemma 3 (item 7 below) were found by the statement reviews, not by
  Lean, since the Lean proof of Lemma 3 goes through the library.

### D10: Remark 2, topology

The paper states convergence for the Gromov–Hausdorff distance. Lean proves convergence in
distribution for the rooted measured Gromov–Hausdorff–Prokhorov topology, with the uniform
measure on vertices, whose image under forgetting the root and the measure is the paper's
statement. **Effect:** stronger.

### Errors in cited works

No error in a work cited by the paper was recorded. The issues with Lemma 2 (D3) and Theorem 2
(D4) lie in the paper's restatements of cited results.

## Corrections to the paper

None of these affects the main results, Lemma 4 and Theorem 3. The only statement that is false
as printed is Remark 3, in the case `μ(0) = 0`. The list was compiled from the statement reviews
and a read-only pass over the paper by an AI model, and checked against the TeX source; it has
not had a separate independent correction audit. Whether and how these corrections are
published is the author's decision. Pages are those of the arXiv v3 PDF.

**Errors in statements (formalized in corrected form):**

1. **Standing assumption (ii)** (Introduction, p. 3). *Problem:* "This means that either the
   variance of μ is positive and finite, or μ([j,∞)) = j^{−θ}L(j)" is not a description of the
   domain of attraction: finite variance forces `θ = 2`, and for `θ = 2` the condition misses
   laws of infinite variance in the Gaussian domain (D1). *Correction:* define the domain of
   attraction by the existence of `B_n > 0` with `W_n/B_n → X_1`; for `θ < 2` this is the
   regularly varying tail condition, for `θ = 2` it is slow variation of the truncated second
   moment, which holds in particular under finite variance or `μ([j,∞)) = j^{−2}L(j)`.
   *Effect:* no result changes; Theorem 1 is formalized with the standard hypothesis.
2. **Remark 3** (§3.2, p. 14). *Problem:* false when `μ(0) = 0`, and silent on the index and
   norming of the limit. *Correction:* assume `μ(0) > 0`; then Theorem 3 holds for `μ` with
   `θ = 2` and `B_n` a norming sequence of the critical tilt (D2). *Effect:* the remark only.

**Imprecisions in statements (formalized in the precise form):**

3. **Lemma 2** (§1.5, p. 7). *Problem:* the conditioning may be on a null event. *Correction:*
   "for every `n ≥ 1` such that `P(ζ_1 = n) > 0`" (D3). *Effect:* none.
4. **Theorem 2** (§3.1, p. 10). *Problem:* different time ranges on the two sides.
   *Correction:* the same range on both sides, `[0, T]` for any `T > 0` (D4). *Effect:* none.
5. **Lemma 4 and Theorem 3** (§3.2, pp. 10 and 12). *Problem:* `t_n` is undefined when
   `P_μ(ζ = n) = 0`. *Correction:* add that `P_μ(ζ = n) > 0` for all large `n` by Lemma 1 and
   only such `n` are considered (D5). *Effect:* none.
6. **Norming sequence after Theorem 1** (§1.4, p. 6). *Problem:* `(B_n)` is called a sequence of
   "positive integers", while Theorem 1 (i) gives positive reals. *Correction:* "positive real
   numbers" (D6). *Effect:* none.

**Errors in a proof and in the abstract:**

7. **Proof of Lemma 3** (§3.3, pp. 14–15). *Problem:* in (i), the display
   `|nφ_n(j) − q_1(j/B_n)| = (j/B_n) |B_n P[W_n = −j] − p_1(j/B_n)|` should end with
   `p_1(−j/B_n)`, since `q_1(x) = x p_1(−x)`; in (ii), `p_1(−k/B_k)` should read `p_1(−j/B_k)`.
   *Effect:* typographical; the argument is unaffected.
8. **Abstract** (p. 1). *Problem:* "a fixed subset of the positive integers" should read
   "nonnegative integers", as in the introduction; the degree set `{0}` (conditioning on the
   number of leaves) is the main case. *Effect:* none.

## Verification and assumptions

The Comparator items concern this repository's first commit, `bbcbd72`; the freeze check and the
audits concern development commit `5d1a604`, whose Lean code differs from it only in module
comments. All were carried out on 16 December 2026. Their outputs are kept in
the project's records, which are not part of the repository.

- **Checked revision:** `bbcbd72c3ca5f3d32275cf57c066807b0c84aafb`, clean working tree, with
  Lean `v4.35.0`, Mathlib `56a0058…` and random-trees-lean `v1.0.1` (`3fe0ebb…`), pinned in
  `lake-manifest.json`. **passed**
- **Build:** `lake build Challenge Solution` passed; `Solution` imports the whole library
  `DuquesneTheorem`. The only warnings were the deliberate `sorry`s of `Challenge.lean`.
  **passed**
- **Axioms:** Comparator reports that only `propext`, `Quot.sound` and `Classical.choice` occur
  in the axiom closure of the compared theorems. The freeze check with axiom inspection passed
  for all 18 declarations (the 17 results and the satisfiability check), with the same three
  axioms and no `sorryAx`. **passed**
- **Semantic dependencies:** the statements rest on `MainAssumptions`, `InDomainOfAttraction`,
  `IsSlowlyVarying`, `offspringVariance`, `IsLatticeSet`, `stepSupport`, `IsNorming`,
  `paperIncrementSeq`, `paperLukasiewiczPath`, `tailWalkHeightLaw`, `exactHeightLaw`,
  `exactHeightContourLaw`, `excHeightPrefixLaw`, `jumpSeqLaw`, `walk`, `hittingTime`, `phi`,
  `phiStar`, `walkPrefix`, `walkUntilHit`, `toPlaneTree` and `scaledTreeSpace` (`Defs.lean`), and
  on the library's trees and their laws, codings, stable density and kernels, excursion measure
  and laws, Skorokhod space and Gromov–Hausdorff–Prokhorov space. Before the statements were
  frozen, an audit checked the library definitions they reach (stable normalization, height
  process, conditioned laws) and found no active fallback value.
- **Statement preservation:**
  - *Ratification:* the author ratified the seven statements of `Statements.lean`, with their
    encoding choices, and then the ten paper results of `OtherStatements.lean`, before proof
    work, on the evidence of the reviews below. The satisfiability check was added afterwards,
    before the freeze; its proof re-audit checked that its witness law is genuine.
  - *Freeze:* freeze record 1 (SHA-256
    `2201962c756672bf2983c43d6e0b48328d99d94888da4a2019c8187e20f3cbab`, clean tree) freezes the
    18 statements and, in full, `Defs.lean`, the root module, `Challenge.lean`, `comparator.json`
    and `Solution.lean`. After the proofs were filled in, the freeze check passed with axiom
    inspection for all 18.
  - *Replay by outsiders:* the freeze record is not in the repository. **passed (internal)**
- **Source-fidelity review:**
  - Statements of `Statements.lean`: an audit by Claude Sonnet 5.5 found no discrepancy; an
    audit by GPT-6.2 Sol found Theorem 3, Lemma 4, Theorem 2 and Proposition 6 faithful with the
    stated encoding choices; blind read-backs by Claude Sonnet 5.5 of Theorems 2 and 3 and
    Lemma 4 restated the intended mathematics; a blind review by GPT-6.3 Astra, from the paper's
    TeX and the elaborated statements only, approved six statements and rejected the first
    version of Theorem 1 (D1), which was then corrected.
  - Statements of `OtherStatements.lean`: an audit by Claude Sonnet 5.5 found all faithful, and a
    blind read-back matched.
  - Proofs: every proof was re-audited by a model of a different family from its author: Claude
    Sonnet 5.5 for the proofs by Kimi K3.1 Pro and GPT-6.2 Sol, Kimi K3.1 Pro for those by
    Claude Opus 5.5. The re-audits checked that the frozen statements were unchanged, looked for
    vacuous hypotheses and active fallback values, and, for Lemma 4 and Theorem 3, that the proof
    follows the paper's route. All 18 were found sound.
  - **passed**
- **Comparator:** run locally with `scripts/local_compare.py`; this is **not an official
  Palomar report**.
  - Configuration `comparator.json` (SHA-256
    `5c98870b8ce1c0436fef000f43bc322b9542c13cc2dfb8f485503ccbc7d69d91`).
  - Compared theorems: 100 declarations, namely the 17 principal declarations `definition2`,
    `proposition1`–`proposition6`, `theorem1`–`theorem3`, `lemma1`–`lemma4`, `remark1`, `remark3`
    (sixteen results of the paper) and `mainAssumptions_witness`, and the 83 construction lemmas
    below.
  - Holes: 83 construction lemmas reached through definitions (extracted `X._proof_N` lemmas,
    proof fields and `IsProbabilityMeasure` facts), each declared on its own line in the
    Challenge. No definition hole.
  - Permitted axioms: `propext`, `Quot.sound` and `Classical.choice`. NanoDa enabled.
  - `Challenge.lean` (989 lines, Mathlib imports only) has SHA-256
    `aec7ee88f2cf7a3b97d980367f65d0f0e1f3b0f6d4e74b295e2bffc7915d8233`.
  - Export hashes: Challenge `22e9078a63a135f5561dfa697b2c594fbc887bd0877c036ec4a261ae538ffc00`,
    Solution `8cb8508dcac01016ffa0cfc5313b6e2eae3c2b47e68b86766dab144e4943ab78`.
  - Outcome: statements and reachable constants match; only permitted axioms occur.
  - Remark 2 is outside the Challenge.
  - **passed (local)**
- **Kernel replay:** `leanchecker` (from the export) and NanoDa ran on the Solution export with
  no error output. **passed**
- **CI:** the workflow `.github/workflows/lean_action_ci.yml` builds `DuquesneTheorem` and
  `Solution` with warnings as errors, elaborates the Challenge and checks the axioms of the 18
  declarations. **passed** on `14c6d6f` ([run 49845365568](https://github.com/igor-kortchemski/duquesne-theorem-lean/actions/runs/49845365568)).
- **Palomar full mechanical preflight** (the submitter's, profile `palomar-standard-v1`, pipeline
  `371b102`, request `dfq12b4vslj6`): status `pass` on `14c6d6f`, with the Challenge trusted
  (Mathlib only), 100 compared declarations, permitted axioms only, and the Lean kernel, con-ron
  (71,289 declarations) and NanoDa accepting the Solution; one warning, that the Challenge exceeds
  the preferred 32 KiB / 300-line review surface ([run 49845396413](https://github.com/igor-kortchemski/duquesne-theorem-lean/actions/runs/49845396413)). This is a
  predictive check, distinct from Palomar's own verification of a submitted commit. **passed**

Building and kernel checking show that the Lean statements are proved from the listed axioms.
They do not show that the statements say what the paper says, and a Challenge and a Solution can
share a misreading of the paper. That is why the statement audits, the blind reviews and the
author's ratification matter.

## How the formalization was produced

**Human decisions.** Igor Kortchemski, the paper's author, made the following decisions: the
scope (every numbered result of arXiv v3, remarks by their precise claims); building on
random-trees-lean `v1.0.1`, reusing its infrastructure and its versions of Theorem 2 and
Proposition 6; the requirement that Lemma 4 and Theorem 3 follow the paper's argument rather
than the library's version of Duquesne's theorem; the rule that a statement false as printed is
proved in corrected form and reported as a correction; the publication target; and the
ratification of all 17 statements before proof work.

**AI assistance, by role:**

- *Coordination, statement drafting, integration, the Comparator Challenge, and the proofs of
  Definition 2 and Propositions 3–6:* Claude Opus 5.5 (Anthropic), in Claude Code.
- *Lean proofs of Theorems 1 and 2, Lemmas 1–3, Propositions 1 and 2, Remarks 1–3, the
  satisfiability check and the bridge:* Kimi K3.1 Pro (Moonshot AI), through Open Math OS, at
  high reasoning effort.
- *Lean proofs of Lemma 4 and Theorem 3:* GPT-6.2 Sol (OpenAI).
- *Statement audits, blind read-backs and proof re-audits:* Claude Sonnet 5.5; *statement audit
  of the main results:* GPT-6.2 Sol; *proof re-audits of the proofs by Claude:* Kimi K3.1 Pro.
- *Blind statement review, and advice on library reuse and on the route for Lemma 4:* GPT-6.3
  Astra (OpenAI).
- *The list of corrections:* a Claude Opus 5.5 worker, checked against the TeX source.
- *This report:* Claude Opus 5.5.

No transcripts are included. No human line-by-line review of the proofs is claimed.

## Unresolved coverage or correspondence obligations

No coverage obligation remains: all 17 in-scope results are proved. What remains open:

1. **The release revision.** Any change to sources, dependencies or configuration after
   `14c6d6f` requires the affected checks to be run again.
2. **Challenge size.** The Challenge (989 lines) exceeds Palomar's preferred review surface,
   because it restates the construction lemmas used inside the definitions.
3. **Comparator scope.** Remark 2 is not in the Challenge, so for it statement preservation rests
   on the freeze record and the audits.
4. **The written proofs.** Where a library theorem replaces the paper's argument (D9), the written
   proof is not checked by Lean. The extension of the results other than Theorem 1 to the whole
   domain of attraction (D1) is not formally verified.
5. **Palomar registration:** not submitted.
