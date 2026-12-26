![Solved Conjectures · Pietro Bogani · Mathematical results with proofs verified in Lean](docs/cover.svg)

[![Verify collection](https://github.com/pietrobogani/solved-conjectures/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/pietrobogani/solved-conjectures/actions/workflows/verify.yml)

A collection of proofs and counterexamples to questions in the mathematical literature, curated by Pietro Bogani. Each entry explains the argument, cites earlier work and describes how AI contributed.

[Verify a proof](docs/verification.md) · [Proof index](CONTENTS.md) · [About](#about-the-collection)

## Tiling and harmonic analysis

**[A counterexample to weak tiling Problem 4.2](results/weak-tiling-4-2/)**  ·  [Lean](lean/weak-tiling-4-2/WeakTiling.problem_4_2.lean#L1011) · [Paper](results/weak-tiling-4-2/paper/weak-tiling.pdf) · [Left to Solve](https://lefttosolve.com/p/WeakTiling.problem_4_2)<br>
Sixty unit intervals weakly tile their complement but cannot tile the line. This answers the question of Kolountzakis, Lev and Matolcsi.

**[Cyclic pd-tiling counterexamples to Problems 1.1 and 1.2](results/cyclic-pd-tiling/)**  ·  [Lean 1.1](lean/cyclic-pd-tiling/Papers/arxiv_2411_03854/CyclicPdCounterexample.lean#L17) · [Lean 1.2](lean/cyclic-pd-tiling/Papers/arxiv_2411_03854/CyclicPdCounterexample.lean#L23) · [Paper](results/cyclic-pd-tiling/paper/cyclic-pd-tiling.pdf)<br>
One 60-point set answers both questions of Kiss, Londner, Matolcsi and Somlai. It pd-tiles, fails (T1) and cannot tile.

**[A counterexample to the clique divisibility conjecture](results/sampling-clique-divisibility/)**  ·  [Lean](lean/sampling-clique-divisibility/SA1/Main.lean#L18) · [Family](lean/sampling-clique-divisibility/SA1/Family.lean#L6) · [Outline](results/sampling-clique-divisibility/paper/sampling-clique-divisibility.pdf)<br>
The largest clique has size 52, which does not divide 1,800. This disproves Conjecture 2 of Siripuram, Wu and Osgood on discrete sampling as printed.

## Graphs and symmetry

**[Equality in the identifying-code bound for triangle-free cubic graphs](results/identifying-code-equality/)**  ·  [Lean](lean/identifying-code-equality/src/ICE/Iff.lean#L54) · [Outline](results/identifying-code-equality/paper/identifying-code-equality.pdf)<br>
Among connected graphs in this class, only K<sub>3,3</sub> attains the 2n/3 bound of Chakraborty, Foucaud, Henning and Lehtilä.

**[Complete classification of quantum symmetry in Johnson graphs](results/johnson-quantum-symmetry/)**  ·  [Lean](lean/johnson-quantum-symmetry/JohnsonQuantum/Main.lean#L36) · [Outline](results/johnson-quantum-symmetry/paper/johnson-quantum-symmetry.pdf)<br>
Only complete graphs on at least four vertices and the octahedron have quantum symmetry. This answers Schmidt’s question, including the case J(6, 3) also listed by Weber.

**[Quantum symmetry of complete directed hypergraphs](results/complete-hypergraph-symmetry/)**  ·  [Lean](lean/complete-hypergraph-symmetry/Faross/Main.lean#L21) · [Outline](results/complete-hypergraph-symmetry/paper/complete-hypergraph-symmetry.pdf)<br>
Every symmetry comes from a vertex permutation, answering Faross’s Question 6.1.

## Operator algebras and quantum information

**[The sharp radius for completely positive circulant matrices](results/circulant-cp-radius/)**  ·  [Lean](lean/circulant-cp-radius/QI1/Main.lean#L10) · [Outline](results/circulant-cp-radius/paper/circulant-cp-radius.pdf)<br>
An exact formula in every dimension from five answers the question of Gulati, Nechita and Singh in Remark V.15.

**[Real projections and Harding–Jager–Smith’s Question 2](results/real-projection-unigroup/)**  ·  [Six lines](lean/real-projection-unigroup/SixRays/Main.lean#L19) · [Minimum](lean/real-projection-unigroup/SixRays/Main.lean#L50) · [Original proof](lean/real-projection-unigroup/HJS/NotQuestion.lean#L523) · [Outline](results/real-projection-unigroup/paper/real-projection-unigroup.pdf)<br>
Two triples of lines have equal projection sums in three dimensions. Six terms are necessary and sufficient for this failure of injectivity.

**[Two counterexamples to HMPS Problem 3.14](results/synchronous-game-ideals/)**  ·  [Lean game](lean/synchronous-game-ideals/Hmps/Small/Main.lean#L70) · [Graph](lean/synchronous-game-ideals/Hmps/Main.lean#L96) · [Outline](results/synchronous-game-ideals/paper/synchronous-game-ideals.pdf)<br>
An eight-question game and a 99-vertex graph disprove equality of the two synchronous game ideals studied by Helton, Meyer, Paulsen and Satriano.

## About the collection

**Lean** checks the formal statements. Each result page explains how those statements answer the published question. The papers and shorter outlines are reading aids. The entries give the review status, credits and any limits on claims of originality.

**Credits and corrections.** I’ve done my best to credit the people whose work contributed to these results. If I’ve missed a contribution or credited it incorrectly, please [open an issue](https://github.com/pietrobogani/solved-conjectures/issues/new) with a link to the entry and the relevant source. I’ll review it and correct the attribution.

The two rings above mark the even and odd positions of the [60-point counterexample](results/cyclic-pd-tiling/) on a circle of 1,800 positions. The connecting lines are decorative.
