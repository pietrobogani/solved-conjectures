[← All results](../../README.md) · Graphs and symmetry

# Equality in the identifying-code bound for cubic graphs

**Only K<sub>3,3</sub> attains the bound of 2n/3** among connected triangle-free cubic graphs on n vertices.

[Equality discussion (§5)](https://arxiv.org/html/2403.17877v4#S5.p2.1) · [PDF · 5 pp.](paper/identifying-code-equality.pdf) · [Lean proof](../../lean/identifying-code-equality/src/ICE/Iff.lean#L54) · [Verification](#lean-verification)

**On this page**  [Question](#question) · [Answer](#answer) · [Proof idea](#proof-idea) · [Prior work](#prior-work) · [Lean verification](#lean-verification) · [Credits and history](#credits-and-history)

## Question

For a vertex v, the trace I<sub>C</sub>(v) = N<sub>G</sub>[v] ∩ C records the members of C in its closed neighbourhood. An **identifying code** C makes all traces nonempty and pairwise distinct. Write γ<sup>ID</sup>(G) for its minimum size.

Chakraborty, Foucaud, Henning and Lehtilä prove γ<sup>ID</sup>(G) ≤ 2n/3 for connected identifiable triangle-free cubic graphs on n vertices in [Corollary 15(a)](https://arxiv.org/html/2403.17877v4#Thmtheorem15) of *Identifying codes in triangle-free graphs of bounded maximum degree* (v4). In [§5](https://arxiv.org/html/2403.17877v4#S5.p2.1) they give K<sub>3,3</sub> as a tight example and report knowing no other. This motivates the classification here. **Which graphs in this class attain equality?**

Identifiability is automatic here. Two distinct vertices with equal closed neighbourhoods would be adjacent and share a third neighbour, forming a triangle.

## Answer

A finite connected simple triangle-free 3-regular graph on n vertices has minimum identifying-code size 2n/3 if and only if it is isomorphic to K<sub>3,3</sub>.

## Proof idea

In a maximum cut, every vertex has at least two neighbours across the cut, since otherwise moving it would increase the cut. Each side therefore dominates. To make both sides identifying codes we repair equal traces caused by internal edges and repeated neighbourhoods.

Outside K<sub>3,3</sub> the combined cost is less than n/3 added vertices. The two codes then total less than 4n/3, so the smaller one has size strictly below 2n/3.

A code with two vertices from each side of K<sub>3,3</sub> attains the bound, and any identifying code must select at least two from each side. [Strict bound](../../lean/identifying-code-equality/src/ICE/Main.lean) · [Equality classification](../../lean/identifying-code-equality/src/ICE/Iff.lean)

## Prior work

Chakraborty, Foucaud, Henning and Lehtilä established the original upper bound and identified K<sub>3,3</sub> as an equality example. The classification here rules out every other equality case in this class. The maximum-cut argument uses [Lemma 5 of the preprint by Büyükçolak and Yetgin](https://arxiv.org/abs/2611.39474v1).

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

**Review record** · [What the checks cover](../../docs/verification.md#reading-the-review-record)

- **Formal statement.** The equivalence in Lean classifies equality in the bound. The authors’ observation in §5 motivated this follow-up.
- **Proof and sources.** AI reviewers checked the argument and its use of the maximum-cut lemma.
- **Human review.** Pietro Bogani reviewed the result for inclusion. No independent human proof review is documented.

[Original entry](https://github.com/pietrobogani/solved-conjectures/commit/2e629b31ba04941f86997dd103437dca2f16fc4a) · 12 December 2026

Pietro Bogani selected the problem, directed the work and reviewed the result for this collection. The paper argument was developed with Claude Code and GPT-6.3 Astra. Claude Code specialists formalized it in Lean, including the final equivalence.

OpenAI Codex prepared the proof outline. The mathematical argument and Lean proof were generated with AI and have not undergone journal peer review.
