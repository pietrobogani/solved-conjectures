![Solved Conjectures · Pietro Bogani · Mathematical results with proofs verified in Lean](docs/cover.svg)

Nine AI-assisted results curated by Pietro Bogani, with Lean proofs and unrefereed notes.

[Tiling](#tiling-and-harmonic-analysis) · [Graphs](#graphs-and-symmetry) · [Operators and quantum information](#operator-algebras-and-quantum-information)<br>
[Proof index](CONTENTS.md) · [Verify a proof](docs/verification.md) · [About](#about-the-collection)

## Tiling and harmonic analysis

The same 60 residues modulo 1,800 give all three counterexamples.

**[A counterexample to weak tiling Problem 4.2](results/weak-tiling-4-2/)**  ·  [Lean](lean/weak-tiling-4-2/WeakTiling.problem_4_2.lean#L1011) · [Paper](results/weak-tiling-4-2/paper/weak-tiling.pdf) · [Left to Solve](https://lefttosolve.com/p/WeakTiling.problem_4_2)<br>
A union of 60 separated unit intervals weakly tiles its complement but cannot tile the line by translations.<br>
[Kolountzakis, Lev and Matolcsi, Problem 4.2](https://arxiv.org/html/2506.23631v2#S4.SS2)

**[Cyclic pd-tiling counterexamples to Problems 1.1 and 1.2](results/cyclic-pd-tiling/)**  ·  [Lean 1.1](lean/cyclic-pd-tiling/Papers/arxiv_2411_03854/CyclicPdCounterexample.lean#L17) · [Lean 1.2](lean/cyclic-pd-tiling/Papers/arxiv_2411_03854/CyclicPdCounterexample.lean#L23) · [Paper](results/cyclic-pd-tiling/paper/cyclic-pd-tiling.pdf)<br>
A 60-point set modulo 1,800 has a positive-definite tiling complement. It fails the Coven–Meyerowitz condition (T1), so it cannot tile by ordinary translations.<br>
[Kiss, Londner, Matolcsi and Somlai, Problem 1.1](https://arxiv.org/html/2411.03854v3#S1.Thmproblem1) and [Problem 1.2](https://arxiv.org/html/2411.03854v3#S1.Thmproblem2) · [Related example by Fan and Kiss](https://arxiv.org/pdf/2612.15147v1#page=2)

**[A counterexample to the clique divisibility conjecture](results/sampling-clique-divisibility/)**  ·  [Lean](lean/sampling-clique-divisibility/SA1/Main.lean#L18) · [Family](lean/sampling-clique-divisibility/SA1/Family.lean#L6) · [Outline](results/sampling-clique-divisibility/paper/sampling-clique-divisibility.pdf)<br>
On these 60 frequencies the largest set of orthogonal Fourier rows has size 52, which does not divide 1,800. A full sampling set would need 60 rows.<br>
[Siripuram, Wu and Osgood, Conjecture 2 in v3](https://arxiv.org/pdf/1411.7086v3#page=16) · [Different hypothesis in v1](https://arxiv.org/pdf/1411.7086v1#page=8)

## Graphs and symmetry

**[Equality in the identifying-code bound for triangle-free cubic graphs](results/identifying-code-equality/)**  ·  [Lean](lean/identifying-code-equality/src/ICE/Iff.lean#L54) · [Outline](results/identifying-code-equality/paper/identifying-code-equality.pdf)<br>
Among connected triangle-free cubic graphs on <i>n</i> vertices, only K<sub>3,3</sub> has minimum identifying-code size 2<i>n</i>/3.<br>
[Chakraborty, Foucaud, Henning and Lehtilä, Corollary 15(a)](https://arxiv.org/html/2403.17877v4#Thmtheorem15) · [Equality discussion in §5](https://arxiv.org/html/2403.17877v4#S5.p2.1)

**[Complete classification of quantum symmetry in Johnson graphs](results/johnson-quantum-symmetry/)**  ·  [Lean](lean/johnson-quantum-symmetry/JohnsonQuantum/Main.lean#L36) · [Outline](results/johnson-quantum-symmetry/paper/johnson-quantum-symmetry.pdf)<br>
Among Johnson graphs, only the complete graphs on at least four vertices and the octahedron have quantum symmetry. In particular, J(6, 3) has none.<br>
[Schmidt, question after Table 2, p. 5](https://arxiv.org/pdf/1906.06537#page=5) · [Thesis §8.2(ii)](https://d-nb.info/1216104816/34#page=142)

**[Quantum symmetry of complete directed hypergraphs](results/complete-hypergraph-symmetry/)**  ·  [Lean](lean/complete-hypergraph-symmetry/Faross/Main.lean#L21) · [Outline](results/complete-hypergraph-symmetry/paper/complete-hypergraph-symmetry.pdf)<br>
With one directed edge per ordered pair of subsets of V, including empty and equal subsets, the quantum automorphism group is the ordinary symmetric group S<sub>V</sub>.<br>
[Faross, Question 6.1](https://www.cambridge.org/core/journals/canadian-mathematical-communications/article/quantum-automorphism-groups-of-hypergraphs/449522C093620D1D7046B6CC81EC6CC6#question1) · [Preprint, Question 6.2](https://arxiv.org/pdf/2405.09894v2#page=46)

## Operator algebras and quantum information

**[The sharp radius for completely positive circulant matrices](results/circulant-cp-radius/)**  ·  [Lean](lean/circulant-cp-radius/QI1/Main.lean#L10) · [Outline](results/circulant-cp-radius/paper/circulant-cp-radius.pdf)<br>
For doubly nonnegative circulants with unit diagonal, a finite formula gives the sharp Euclidean radius around the all-ones first row that guarantees complete positivity in every dimension <i>d</i> ≥ 5.<br>
[Gulati, Nechita and Singh, Remark V.15](https://arxiv.org/pdf/2501.04786v2#page=24)

**[Real projections and Harding–Jager–Smith’s Question 2](results/real-projection-unigroup/)**  ·  [Six lines](lean/real-projection-unigroup/SixRays/Main.lean#L19) · [Minimum](lean/real-projection-unigroup/SixRays/Main.lean#L50) · [Original proof](lean/real-projection-unigroup/HJS/NotQuestion.lean#L523) · [Outline](results/real-projection-unigroup/paper/real-projection-unigroup.pdf)<br>
In ℝ³ two triples of lines give distinct elements of the unigroup but the same sum of projections under the natural map. Six signed terms are minimal.<br>
[Harding, Jager and Smith, Question 2, p. 546](https://math.nmsu.edu/people/personal-pages/files/2005-Group-valued-measures.pdf#page=8)

**[Two counterexamples to HMPS Problem 3.14](results/synchronous-game-ideals/)**  ·  [Lean game](lean/synchronous-game-ideals/Hmps/Small/Main.lean#L70) · [Graph](lean/synchronous-game-ideals/Hmps/Main.lean#L96) · [Outline](results/synchronous-game-ideals/paper/synchronous-game-ideals.pdf)<br>
For an eight-question game and a 99-vertex graph colouring game, the hereditary ideal is strictly smaller than the intersection of all Hilbert-space representation kernels.<br>
[Helton, Meyer, Paulsen and Satriano, Problem 3.14, p. 341](https://nyjm.albany.edu/j/2019/25-16p.pdf#page=14)

## About the collection

Pietro Bogani directed the projects. Each entry explains how the Lean theorem answers the source question, credits prior work and identifies the AI systems that produced the argument and formal proof. The two papers and seven outlines have not been peer reviewed.

**Credits and corrections.** I’ve done my best to credit the people whose work contributed to these results. If I’ve missed a contribution or credited it incorrectly, please [open an issue](https://github.com/pietrobogani/solved-conjectures/issues/new) with a link to the entry and the relevant source. I’ll review it and correct the attribution.

The two rings above mark the even and odd positions of the [60-point counterexample](results/cyclic-pd-tiling/) on a circle of 1,800 positions. Doubling the residues places the intervals. The residues themselves select the sampling frequencies. The connecting lines are decorative.

**Verification.** Lean checks the proofs against the formal statements. The latest check on the main branch can cover documentation alone. [Verification guide](docs/verification.md) · [Run history](https://github.com/pietrobogani/solved-conjectures/actions/workflows/verify.yml)

[![Verify collection](https://github.com/pietrobogani/solved-conjectures/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/pietrobogani/solved-conjectures/actions/workflows/verify.yml)
