![Solved Conjectures · Pietro Bogani · Mathematical results with proofs verified in Lean](docs/cover.svg)

A collection of proofs and counterexamples to questions in the mathematical literature, curated by Pietro Bogani. Each entry explains the argument, cites earlier work and describes how AI contributed.

[Verify a proof](docs/verification.md) · [Proof index](CONTENTS.md) · [About](#about-the-collection)

## Tiling and harmonic analysis

**[Weak tiling on the line](results/weak-tiling-4-2/)**  ·  [Lean](lean/weak-tiling-4-2/WeakTiling.problem_4_2.lean#L1011) · [Paper](results/weak-tiling-4-2/paper/weak-tiling.pdf) · [Left to Solve](https://lefttosolve.com/p/WeakTiling.problem_4_2)<br>
60 unit intervals weakly tile their complement but cannot tile the line.

**[Cyclic pd-tiling](results/cyclic-pd-tiling/)**  ·  [Lean 1.1](lean/cyclic-pd-tiling/Papers/arxiv_2411_03854/CyclicPdCounterexample.lean#L17) · [Lean 1.2](lean/cyclic-pd-tiling/Papers/arxiv_2411_03854/CyclicPdCounterexample.lean#L23) · [Paper](results/cyclic-pd-tiling/paper/cyclic-pd-tiling.pdf)<br>
A 60-point set admits a positive-definite tiling but no ordinary tiling. It also fails condition (T1).

**[Discrete sampling](results/sampling-clique-divisibility/)**  ·  [Lean](lean/sampling-clique-divisibility/SA1/Main.lean#L18) · [Family](lean/sampling-clique-divisibility/SA1/Family.lean#L6)<br>
The largest clique has size 52. Since 52 does not divide 1,800, Conjecture 2 fails as printed.

## Graphs and symmetry

**[Identifying codes](results/identifying-code-equality/)**  ·  [Lean](lean/identifying-code-equality/src/ICE/Iff.lean#L54)<br>
Only K<sub>3,3</sub> attains the bound of 2n/3 among connected triangle-free cubic graphs.

**[Johnson graphs](results/johnson-quantum-symmetry/)**  ·  [Lean](lean/johnson-quantum-symmetry/JohnsonQuantum/Main.lean#L36) · [Outline](results/johnson-quantum-symmetry/paper/johnson-quantum-symmetry.pdf)<br>
Only complete graphs on at least four vertices and the octahedron have quantum symmetry.

**[Directed hypergraphs](results/complete-hypergraph-symmetry/)**  ·  [Lean](lean/complete-hypergraph-symmetry/Faross/Main.lean#L21) · [Outline](results/complete-hypergraph-symmetry/paper/complete-hypergraph-symmetry.pdf)<br>
Every quantum symmetry of the complete directed hypergraph comes from a vertex permutation.

## Operator algebras and quantum information

**[Circulant matrices](results/circulant-cp-radius/)**  ·  [Lean](lean/circulant-cp-radius/QI1/Main.lean#L10)<br>
An exact formula gives the sharp radius for complete positivity in every dimension from five.

**[Real projections](results/real-projection-unigroup/)**  ·  [Lean](lean/real-projection-unigroup/HJS/NotQuestion.lean#L523)<br>
Two lists of six lines in three dimensions disprove the proposed isomorphism.

**[Synchronous games](results/synchronous-game-ideals/)**  ·  [Lean game](lean/synchronous-game-ideals/Hmps/Small/Main.lean#L70) · [Graph](lean/synchronous-game-ideals/Hmps/Main.lean#L96) · [Outline](results/synchronous-game-ideals/paper/synchronous-game-ideals.pdf)<br>
An eight-question game and a graph with 99 vertices both disprove equality of the two ideals.

## About the collection

**Lean** checks the formal statements. Each result page explains how those statements answer the published question. The papers and shorter outlines are reading aids. The entries give the review status, credits and any limits on claims of originality.

The two rings above mark the even and odd positions of the [60-point counterexample](results/cyclic-pd-tiling/) on a circle of 1,800 positions. The connecting lines are decorative.
