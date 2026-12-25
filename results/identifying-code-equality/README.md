[← All results](../../README.md) · Graphs and symmetry

# Equality in the identifying-code bound for triangle-free cubic graphs

**Only the complete bipartite graph K<sub>3,3</sub> attains the upper bound.**

[Original paper](https://arxiv.org/html/2403.17877v4#S5) · [Proof outline (PDF)](paper/identifying-code-equality.pdf) · [Lean proof](../../lean/identifying-code-equality/src/ICE/Iff.lean#L54) · [Verification](#lean-verification)

**On this page**  [Question](#question) · [Answer](#answer) · [Proof idea](#proof-idea) · [Prior work](#prior-work) · [Lean verification](#lean-verification) · [Credits and history](#credits-and-history)

## Question

An identifying code is a set of vertices whose intersections with the closed neighborhoods of all vertices are nonempty and pairwise distinct.

Which finite connected triangle-free cubic graphs attain the bound 2n/3, where n is the number of vertices? The bound and known equality cases appear in [Chakraborty, Foucaud, Henning and Lehtilä, Corollary 15(a) and Section 5](https://arxiv.org/html/2403.17877v4#S5).

## Answer

A finite connected simple triangle-free 3-regular graph on n vertices has minimum identifying-code size 2n/3 if and only if it is isomorphic to K<sub>3,3</sub>.

## Proof idea

The proof uses a maximum cut to construct identifying codes on the two sides. It repairs collisions arising from internal edges and repeated neighborhoods and counts the repairs to obtain a strict bound for graphs other than K<sub>3,3</sub>. A code with two vertices from each side of K<sub>3,3</sub> attains the bound, and any identifying code must select at least two from each side. [Strict bound](../../lean/identifying-code-equality/src/ICE/Main.lean) · [Equality classification](../../lean/identifying-code-equality/src/ICE/Iff.lean)

## Prior work

Chakraborty, Foucaud, Henning and Lehtilä established the original upper bound and identified K<sub>3,3</sub> as an equality example. The classification here rules out every other equality case in this class. The maximum-cut argument uses [Büyükçolak and Yetgin, Lemma 5](https://arxiv.org/abs/2611.39474v1).

## Lean verification

[LaTeX source](paper/identifying-code-equality.tex) · [Proof-to-Lean map](paper/literature-links.jsonl) · [Lean project](../../lean/identifying-code-equality/)

The main declaration is [`IdentifyingCodeEquality.idNumber_eq_two_thirds_iff`](../../lean/identifying-code-equality/src/ICE/Iff.lean#L54). The build prints its axiom dependencies, which are `propext`, `Classical.choice`, and `Quot.sound`.

The project pins [Lean v4.33.1](../../lean/identifying-code-equality/lean-toolchain) and [Mathlib v4.33.1 and its dependencies](../../lean/identifying-code-equality/lake-manifest.json). From the repository root, with [Elan](https://github.com/leanprover/elan) installed, run the following commands.

```sh
cd lean/identifying-code-equality
lake exe cache get
lake build +ICE.Iff:olean
```

To rebuild the outline, run `tectonic identifying-code-equality.tex` in the [paper directory](paper/).

## Credits and history

[Original entry](https://github.com/pietrobogani/solved-conjectures/commit/2e629b31ba04941f86997dd103437dca2f16fc4a) · 12 December 2026

Pietro Bogani selected the problem, directed the work and reviewed the result for this collection. The paper argument was developed with Claude Code and GPT-6.3 Astra. Claude Code specialists formalized it in Lean, including the final equivalence.

OpenAI Codex prepared the proof outline. The mathematical argument and Lean proof were generated with AI and have not undergone journal peer review.
