# Solved conjectures

A collection of mathematical results curated by Pietro Bogani. Each entry gives the original question, the precise result, and instructions for checking the Lean formalization. Entries with an accompanying paper or a Left to Solve submission link to it.

[Browse the catalogue](CONTENTS.md) · [Verification guide](docs/verification.md)

| Result | Verification |
| --- | --- |
| [Weak Tiling Problem 4.2](results/weak-tiling-4-2/) — 60 separated unit intervals weakly tile their complement and admit no proper tiling by real translates. | AI-generated paper and Lean proof. First version, with a revised paper to follow. [Lean proof](lean/weak-tiling-4-2/WeakTiling.problem_4_2.lean#L1011) · [Paper with Lean links](results/weak-tiling-4-2/paper/weak-tiling.pdf) |
| [Cyclic pd-tiling Problems 1.1 and 1.2](results/cyclic-pd-tiling/) — a 60-point set in the cyclic group of order 1800 has a pd-tiling complement, fails (T1), and has no proper tiling complement. | AI-generated paper and Lean proofs. Unrefereed first version. [Lean proofs](lean/cyclic-pd-tiling/Papers/arxiv_2411_03854/CyclicPdCounterexample.lean#L17) · [Paper with Lean links](results/cyclic-pd-tiling/paper/cyclic-pd-tiling.pdf) |
| [Identifying-code equality](results/identifying-code-equality/) — among connected triangle-free cubic graphs, only \(K_{3,3}\) has minimum identifying-code size \(2n/3\). | [AI-assisted, Lean-verified proof](lean/identifying-code-equality/src/ICE/Iff.lean) |
| [Clique divisibility in discrete sampling](results/sampling-clique-divisibility/) — counterexamples to Conjecture 2 of Siripuram, Wu and Osgood as printed. The maximum clique size is 52 at order 1800 and 52m at order 1800m for every positive integer m. | AI-generated, Lean-verified [disproof](lean/sampling-clique-divisibility/SA1/Main.lean#L18) and [infinite family](lean/sampling-clique-divisibility/SA1/Family.lean#L6) |
| [Sharp radius for completely positive circulants](results/circulant-cp-radius/) — an exact finite formula in every dimension from five, answering Gulati, Nechita and Singh’s radius question. | [AI-generated, Lean-verified proof](lean/circulant-cp-radius/QI1/Main.lean#L10) |
| [Real projections and the unigroup](results/real-projection-unigroup/) — a counterexample in real dimension three to Harding, Jager and Smith’s Question 2. | [AI-generated, Lean-verified disproof](lean/real-projection-unigroup/HJS/NotQuestion.lean#L523) |
| [Quantum symmetry of Johnson graphs](results/johnson-quantum-symmetry/) — only complete graphs on at least four vertices and the octahedron have quantum symmetry. | [AI-generated, Lean-verified proof](lean/johnson-quantum-symmetry/JohnsonQuantum/Main.lean#L36) · [Proof outline](results/johnson-quantum-symmetry/paper/johnson-quantum-symmetry.pdf) |
| [Complete directed hypergraphs](results/complete-hypergraph-symmetry/) — the quantum automorphism group is the ordinary symmetric group. | [AI-generated, Lean-verified proof](lean/complete-hypergraph-symmetry/Faross/Main.lean#L21) · [Proof outline](results/complete-hypergraph-symmetry/paper/complete-hypergraph-symmetry.pdf) |
