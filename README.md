# A simple proof of Duquesne's theorem on contour processes of conditioned Galton–Watson trees

[![CI](https://github.com/igor-kortchemski/duquesne-theorem-lean/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/duquesne-theorem-lean/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

Status, December 2026: on commit `14c6d6f`, the submitter's
[Palomar full mechanical preflight](https://github.com/igor-kortchemski/duquesne-theorem-lean/actions/runs/49845396413) passed (comparison of the
Challenge and the Solution, permitted axioms, kernel replay by the Lean kernel, con-ron and
NanoDa) and [CI](https://github.com/igor-kortchemski/duquesne-theorem-lean/actions/runs/49845365568) passed; later commits change documentation only.
A local run of the Comparator tools with `scripts/local_compare.py` also passed on the first
commit, `bbcbd72`. The preflight is distinct from Palomar's own verification of a submitted
commit. The CI badge shows the build of the current `main`.

Lean 4 formalization of *A simple proof of Duquesne's theorem on contour processes of conditioned
Galton–Watson trees* by Igor Kortchemski ([arXiv:1109.4138v3](https://arxiv.org/abs/1109.4138v3)),
published in *Séminaire de Probabilités XLV*, Lecture Notes in Math. 2078, Springer (2013),
537–558; numbering follows arXiv v3. **All 17 statements of the paper that assert something
(Theorems 1–3, Lemmas 1–4, Propositions 1–6, Remarks 1–3 and the existence claim of Definition 2)
are proved, Remark 3 in corrected form. The proofs use only the axioms `propext`,
`Classical.choice` and `Quot.sound`, with no `sorry` outside the Challenge.**
Links: [statements](DuquesneTheorem/Statements.lean) ·
[correspondence record](FORMALIZATION_REPORT.md) · [verification](#verify).

## Main results

Let $\mu$ be a critical, aperiodic offspring distribution in the domain of attraction of a stable
law of index $\theta\in(1,2]$, let $W_n=U_1+\dots+U_n-n$ with $U_i$ i.i.d. of law $\mu$, and let
$B_n$ be a norming sequence: $W_n/B_n\to X_1$, where $X$ is the spectrally positive Lévy process
with $E[e^{-\lambda X_t}]=e^{t\lambda^\theta}$. Let $H$ be its continuous-time height process,
$N$ the Itô excursion measure of $X$ above its infimum, $\zeta$ the lifetime, and $t_n$ a
Galton–Watson tree with offspring law $\mu$ conditioned to have $n$ vertices. Duquesne's theorem
says that the rescaled height and contour functions of $t_n$ converge to the normalized excursion
of $H$. Below, $\zeta_j$ is the hitting time of $-j$ by $W$, $\varphi_n(j)=P(\zeta_j=n)$,
$\varphi^*_n(j)=P(\zeta_j\ge n)$, and $q_s(x)=(x/s)\,p_s(-x)$ with $p_s$ the density of $X_s$.

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 3 | [`theorem3`](DuquesneTheorem/Statements.lean#L123) | $P_\mu(\zeta=n)>0$ for all large $n$, and $\big(\tfrac{B_n}{n}H_{nt}(t_n),\tfrac{B_n}{n}C_{2nt}(t_n)\big)_{0\le t\le1}\to(H_t,H_t)_{0\le t\le1}$ under $N(\cdot\mid\zeta=1)$, in distribution |
| Lemma 4 | [`lemma4`](DuquesneTheorem/Statements.lean#L114) | for $a\in(0,1)$, $\big(\tfrac{B_n}{n}H_{nt}(t_n)\big)_{0\le t\le a}\to(H_t)_{0\le t\le a}$ under $N(\cdot\mid\zeta=1)$ in distribution in $C([0,a],\mathbb R)$ |
| Theorem 2 | [`theorem2`](DuquesneTheorem/Statements.lean#L94) | (Duquesne–Le Gall) if $t_n$ has law $P_\mu(\cdot\mid\zeta\ge n)$, then for every $T>0$, $\big(W_{\lfloor nt\rfloor}(t_n)/B_n,\tfrac{B_n}{n}H_{nt}(t_n)\big)_{0\le t\le T}\to(X_t,H_t)_{0\le t\le T}$ under $N(\cdot\mid\zeta>1)$ |
| Proposition 6 | [`proposition6`](DuquesneTheorem/Statements.lean#L79) | $N\big(G\,\Gamma_a(X_a)\mid\zeta>1\big)=N(G\mid\zeta=1)$ for bounded measurable $G\ge0$ of $(X_t,H_t)_{0\le t\le a}$, where $\Gamma_a(x)=\theta q_{1-a}(x)/\int_{1-a}^\infty q_s(x)\,ds$ |
| Lemma 3 | [`lemma3`](DuquesneTheorem/Statements.lean#L100) | for $\alpha>0$, uniformly in $1\le k\le\alpha B_n$: $n\varphi_n(k)-q_1(k/B_n)\to0$ and $\varphi^*_n(k)-\int_1^\infty q_s(k/B_n)\,ds\to0$ |
| Lemma 2 | [`lemma2`](DuquesneTheorem/Statements.lean#L61) | (Le Gall–Miermont) if $P(\zeta_1=n)>0$, the law of $(W_0,\dots,W_{\lfloor an\rfloor})$ given $\zeta_1=n$ has density $\frac{\varphi_{n-\lfloor an\rfloor}(W_{\lfloor an\rfloor}+1)/\varphi_n(1)}{\varphi^*_{n-\lfloor an\rfloor}(W_{\lfloor an\rfloor}+1)/\varphi^*_n(1)}$ with respect to its law given $\zeta_1\ge n$ |
| Theorem 1 | [`theorem1`](DuquesneTheorem/Statements.lean#L46) | (local limit theorem) for a centred non-lattice walk with jumps in $\mathbb N\cup\{-1\}$ that admits a norming sequence: an increasing one $a_n$ exists, and every such $a_n$ satisfies $\sup_k\lvert a_nP(Y_n=k)-p_1(k/a_n)\rvert\to0$ and $a_n=n^{1/\theta}l(n)$ with $l$ slowly varying |
| Lemma 1 | [`lemma1`](DuquesneTheorem/OtherStatements.lean#L89) | $P_\mu(\zeta=n)\sim p_1(0)/(nB_n)$ and $P_\mu(\zeta\ge n)\sim\theta p_1(0)/B_n$ |
| Remark 2 | [`remark2`](DuquesneTheorem/OtherStatements.lean#L125) | $t_n$, with graph distance multiplied by $B_n/n$ and uniform measure, converges in distribution to the $\theta$-stable tree for the rooted measured Gromov–Hausdorff–Prokhorov topology |
| Remark 3, corrected | [`remark3`](DuquesneTheorem/OtherStatements.lean#L137) | if $\mu$ has mean $>1$, $\mu(0)>0$ and is aperiodic, a critical tilt $\mu'(k)=cs^k\mu(k)$, $s\in(0,1)$, satisfies the assumptions with $\theta=2$ and gives the same conditioned trees at every size of positive probability, so Theorem 3 holds for $\mu$ with $\theta=2$ and a norming sequence of $\mu'$ |

The paper's assumption (ii) describes the domain of attraction incorrectly: it misses part of the
Gaussian domain and allows finite variance with $\theta<2$. Theorem 1 therefore takes the standard
hypothesis that a norming sequence exists; the other results keep (ii) as printed, with $\theta=2$
in the finite-variance case. Remark 3 needs $\mu(0)>0$ and then gives a Brownian limit. Lemma 2
assumes $P(\zeta_1=n)>0$, and the results involving $B$ hold for every norming sequence. These
and the paper's other corrections, eight in all, are listed in the report's
[Corrections to the paper](FORMALIZATION_REPORT.md#corrections-to-the-paper). The
[correspondence record](FORMALIZATION_REPORT.md) maps all 17 results (Definitions 1, 3 and 4 are
encodings) and records the encodings, the proof routes and the verification.

## Where to start

- [Challenge.lean](Challenge.lean): every result except Remark 2, the satisfiability check, and
  every definition they reach, importing only Mathlib. Its `sorry`s are deliberate holes, filled by
  [Solution.lean](Solution.lean): the statements and construction lemmas used inside definitions.
- [Statements.lean](DuquesneTheorem/Statements.lean) (Theorems 1–3, Lemmas 2–4, Proposition 6) and
  [OtherStatements.lean](DuquesneTheorem/OtherStatements.lean) (Definition 2, Propositions 1–5,
  Lemma 1, Remarks 1–3, and `mainAssumptions_witness`, a check that the standing assumptions are
  satisfiable), with the definitions of [Defs.lean](DuquesneTheorem/Defs.lean).
- [Proofs/](DuquesneTheorem/Proofs): one module per result; [Lemma4.lean](DuquesneTheorem/Proofs/Lemma4.lean)
  and [Theorem3.lean](DuquesneTheorem/Proofs/Theorem3.lean) carry the paper's argument.
- [random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) (v1.0.1, a Lake
  dependency): trees, the Galton–Watson law, stable processes, excursions, Skorokhod space and the
  GHP topology. It proves Duquesne's theorem in its own encoding; Lemma 4 and Theorem 3 here don't use it.

## Verify

The project pins Lean `v4.35.0`, Mathlib `v4.35.0` (commit `56a005855ea17e0b0958f73ec801ae140b0a1679`)
and random-trees-lean `v1.0.1` (commit `3fe0ebb65a83f140bcdc288df6a00d659476cba3`); all
dependencies are locked in [lake-manifest.json](lake-manifest.json). Install Lean with the
[official guide](https://leanprover-community.github.io/install/project.html), then run:

```bash
git clone https://github.com/igor-kortchemski/duquesne-theorem-lean.git
cd duquesne-theorem-lean
lake exe cache get
lake build DuquesneTheorem Solution
```

Do not run `lake update`; random-trees-lean is built from source. To print the axioms of the main
results (each should list only `propext`, `Classical.choice` and `Quot.sound`):

```bash
{ echo 'import DuquesneTheorem'
  printf '#print axioms DuquesneTheorem.%s\n' theorem1 lemma2 proposition6 theorem2 \
    lemma3 lemma4 theorem3 remark2 remark3; } > ../axioms.lean
lake env lean ../axioms.lean
```

To compare the Challenge with the Solution, run `python3 -I scripts/local_compare.py ../compare-out`
from the clone (the output folder must lie outside the checkout and be new or empty). It checks
that the declarations of [comparator.json](comparator.json) match and use only the permitted
axioms, replays the Solution in `leanchecker` and NanoDa, and writes logs and `result.json`; it
runs without the Linux sandbox of `lake comparator` and is not an official Palomar report. The
[CI workflow](.github/workflows/lean_action_ci.yml) builds the library and the Solution with
warnings as errors, elaborates the Challenge and checks the axioms of the 18 declarations; it does
not run Comparator. To browse the code, open the cloned folder in VS Code with the Lean 4 extension.

## How it was made

The formalization was produced with AI assistance under the direction of Igor Kortchemski, the
author of the paper, who set the scope, chose to build on random-trees-lean, required Lemma 4 and
Theorem 3 to follow the paper's argument, and ratified all 17 statements before proof work. Claude
Code with Claude Opus 5.5 coordinated, drafted the statements, wrote the Challenge and the short
proofs (Definition 2, Propositions 3–6); Kimi K3.1 Pro wrote most proofs; GPT-6.2 Sol wrote Lemma 4
and Theorem 3. Claude Sonnet 5.5 and GPT-6.2 Sol audited the statements, Claude Sonnet 5.5 read
them back blind, and GPT-6.3 Astra reviewed the main statements blind; that review found the
problem with Theorem 1's hypothesis. Every proof was re-audited by a model of a different family
from its author. The Lean kernel checks the proofs; no human line-by-line review is claimed.

## License and citation

The Lean code is licensed under [Apache-2.0](LICENSE). The license does not cover the paper,
which is not redistributed here. Maintainer: Igor Kortchemski. To cite the mathematics, cite the
paper; to cite this formalization, see [CITATION.cff](CITATION.cff) and give the commit used.
Report problems or propose changes through the
[issue tracker](https://github.com/igor-kortchemski/duquesne-theorem-lean/issues) or a pull
request, keeping the pinned versions and the statements unchanged.
