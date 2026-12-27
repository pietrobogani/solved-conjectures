![Solved Conjectures & Open Problems · 60 dots arranged on two rings](docs/cover.svg)

Nine results with AI-generated arguments and Lean proofs, curated by Pietro Bogani. The notes have not been peer reviewed.

[Tiling](#tiling-and-harmonic-analysis) · [Graphs](#graphs-and-symmetry) · [Operators and quantum information](#operator-algebras-and-quantum-information)<br>
[Proof index](CONTENTS.md) · [What Lean checks](docs/verification.md) · [About](#about-the-collection)

## Tiling and harmonic analysis

**About the illustration.** The 60 dots represent the counterexample that started this project. Each dot corresponds to one of 60 carefully chosen positions among 1,800 possibilities. Remarkably, the same mathematical construction provides counterexamples to three different problems in tiling and Fourier analysis.

**[Weak tiling by a finite union of intervals](results/weak-tiling-4-2/)**  ·  [Lean](lean/weak-tiling-4-2/WeakTiling.problem_4_2.lean#L1011) · [PDF · 4 pp.](results/weak-tiling-4-2/paper/weak-tiling.pdf) · [Left to Solve](https://lefttosolve.com/p/WeakTiling.problem_4_2)<br>
**Question** If a union of three or more intervals weakly tiles its complement, must it tile the line by translations?<br>
**Answer** No. A union of 60 separated unit intervals weakly tiles its complement but cannot tile the line.<br>
[Kolountzakis, Lev and Matolcsi, Problem 4.2](https://arxiv.org/html/2506.23631v2#S4.SS2)

**[Positive-definite tiling in cyclic groups](results/cyclic-pd-tiling/)**  ·  [Lean 1.1](lean/cyclic-pd-tiling/Papers/arxiv_2411_03854/CyclicPdCounterexample.lean#L17) · [Lean 1.2](lean/cyclic-pd-tiling/Papers/arxiv_2411_03854/CyclicPdCounterexample.lean#L23) · [PDF · 3 pp.](results/cyclic-pd-tiling/paper/cyclic-pd-tiling.pdf)<br>
**Question** Does positive-definite tiling force ordinary tiling and the Coven–Meyerowitz conditions?<br>
**Answer** No to both. The 60-point set fails (T1), which also rules out ordinary tiling.<br>
[Kiss, Londner, Matolcsi and Somlai, Problem 1.1](https://arxiv.org/html/2411.03854v3#S1.Thmproblem1) and [Problem 1.2](https://arxiv.org/html/2411.03854v3#S1.Thmproblem2) · [Related example by Fan and Kiss](https://arxiv.org/pdf/2612.15147v1#page=2)

**[Clique divisibility in Fourier sampling](results/sampling-clique-divisibility/)**  ·  [Lean](lean/sampling-clique-divisibility/SA1/Main.lean#L18) · [Lean · family](lean/sampling-clique-divisibility/SA1/Family.lean#L6) · [PDF · 3 pp.](results/sampling-clique-divisibility/paper/sampling-clique-divisibility.pdf)<br>
**Question** Must the largest clique in the difference graph of a circular convolution idempotent have size dividing the group order?<br>
**Answer** No. The maximum is 52 for a group of order 1,800. The construction also gives an infinite family.<br>
[Siripuram, Wu and Osgood, Conjecture 2 in v3](https://arxiv.org/pdf/1411.7086v3#page=16) · [Different hypothesis in v1](https://arxiv.org/pdf/1411.7086v1#page=8)

## Graphs and symmetry

**[Equality in the identifying-code bound for cubic graphs](results/identifying-code-equality/)**  ·  [Lean](lean/identifying-code-equality/src/ICE/Iff.lean#L54) · [PDF · 5 pp.](results/identifying-code-equality/paper/identifying-code-equality.pdf)<br>
**Follow-up** Which connected triangle-free cubic graphs on n vertices have minimum identifying-code size 2n/3?<br>
**Answer** Only the complete bipartite graph K<sub>3,3</sub>.<br>
[Chakraborty, Foucaud, Henning and Lehtilä, Corollary 15(a)](https://arxiv.org/html/2403.17877v4#Thmtheorem15) · [Motivated by the remark in §5](https://arxiv.org/html/2403.17877v4#S5.p2.1)

**[Quantum symmetry of Johnson graphs](results/johnson-quantum-symmetry/)**  ·  [Lean](lean/johnson-quantum-symmetry/JohnsonQuantum/Main.lean#L36) · [PDF · 5 pp.](results/johnson-quantum-symmetry/paper/johnson-quantum-symmetry.pdf)<br>
**Question** Does J(6, 3) have quantum symmetry? Which other Johnson graphs do?<br>
**Answer** J(6, 3) does not. Only complete graphs on at least four vertices and the octahedron do.<br>
[Schmidt, question after Table 2, p. 5](https://arxiv.org/pdf/1906.06537#page=5) · [Thesis §8.2(ii)](https://d-nb.info/1216104816/34#page=142)

**[Quantum symmetry of complete directed hypergraphs](results/complete-hypergraph-symmetry/)**  ·  [Lean](lean/complete-hypergraph-symmetry/Faross/Main.lean#L21) · [PDF · 2 pp.](results/complete-hypergraph-symmetry/paper/complete-hypergraph-symmetry.pdf)<br>
**Question** Which quantum symmetries remain when every ordered pair of vertex subsets defines one directed edge?<br>
**Answer** Every symmetry is an ordinary permutation of the vertices, which determines the action on edges.<br>
[Faross, Question 6.1](https://www.cambridge.org/core/journals/canadian-mathematical-communications/article/quantum-automorphism-groups-of-hypergraphs/449522C093620D1D7046B6CC81EC6CC6#question1) · [Preprint, Question 6.2](https://arxiv.org/pdf/2405.09894v2#page=46)

## Operator algebras and quantum information

**[A finite formula for the sharp radius of completely positive circulants](results/circulant-cp-radius/)**  ·  [Lean](lean/circulant-cp-radius/QI1/Main.lean#L10) · [PDF · 5 pp.](results/circulant-cp-radius/paper/circulant-cp-radius.pdf)<br>
**Question** How large a ball around the all-ones first row guarantees complete positivity for doubly nonnegative circulants with unit diagonal?<br>
**Answer** A finite maximization gives the exact Euclidean radius in every dimension d ≥ 5.<br>
[Gulati, Nechita and Singh, Remark V.15](https://arxiv.org/pdf/2501.04786v2#page=24)

**[Real projections and the unigroup of subspaces](results/real-projection-unigroup/)**  ·  [Lean · six lines](lean/real-projection-unigroup/SixRays/Main.lean#L19) · [Minimum](lean/real-projection-unigroup/SixRays/Main.lean#L50) · [Original proof](lean/real-projection-unigroup/HJS/NotQuestion.lean#L523) · [PDF · 5 pp.](results/real-projection-unigroup/paper/real-projection-unigroup.pdf)<br>
**Question** In every real Hilbert space of dimension at least three, is the natural map from the unigroup to the group generated by projections injective?<br>
**Answer** No. Two triples of lines in ℝ³ have equal projection sums but represent different elements. Six signed terms are minimal there.<br>
[Harding, Jager and Smith, Question 2, p. 546](https://math.nmsu.edu/people/personal-pages/files/2005-Group-valued-measures.pdf#page=8)

**[Two counterexamples to HMPS Problem 3.14](results/synchronous-game-ideals/)**  ·  [Lean · game](lean/synchronous-game-ideals/Hmps/Small/Main.lean#L70) · [Lean · graph](lean/synchronous-game-ideals/Hmps/Main.lean#L96) · [PDF · 4 pp.](results/synchronous-game-ideals/paper/synchronous-game-ideals.pdf)<br>
**Question** Do Hilbert-space representations detect every nonzero element of a synchronous game’s hereditary quotient?<br>
**Answer** No. An eight-question game and a graph colouring game on 99 vertices both give counterexamples.<br>
[Helton, Meyer, Paulsen and Satriano, Problem 3.14, p. 341](https://nyjm.albany.edu/j/2019/25-16p.pdf#page=14)

## About the collection

Pietro Bogani directed the projects. This selection includes answers to published questions, counterexamples and a classification motivated by a remark. Each entry links to the source, the proof and a record of who checked what under **Credits and history**.

**Credits and corrections.** I’ve done my best to credit the people whose work contributed to these results. If I’ve missed a contribution or credited it incorrectly, please [open an issue](https://github.com/pietrobogani/solved-conjectures/issues/new) with a link to the entry and the relevant source. I’ll review it and correct the attribution.

**Verification.** Lean checks each proof against its formal statement. Matching that statement to the published question takes a separate review. [How verification works](docs/verification.md) · [Full check of all nine projects, 26 December 2026](https://github.com/pietrobogani/solved-conjectures/actions/runs/51958249551)

The badge shows the latest run on `main`, which can cover documentation alone.

[![Verify collection](https://github.com/pietrobogani/solved-conjectures/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/pietrobogani/solved-conjectures/actions/workflows/verify.yml)
