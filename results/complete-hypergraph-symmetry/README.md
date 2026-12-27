[← All results](../../README.md) · Graphs and symmetry

# Quantum symmetry of complete directed hypergraphs

**Every symmetry comes from an ordinary permutation of the vertices.** The quantum automorphism group is the symmetric group S<sub>V</sub> for every finite vertex set V.

[Question 6.1](https://www.cambridge.org/core/journals/canadian-mathematical-communications/article/quantum-automorphism-groups-of-hypergraphs/449522C093620D1D7046B6CC81EC6CC6#question1) · [PDF · 2 pp.](paper/complete-hypergraph-symmetry.pdf) · [Lean proof](../../lean/complete-hypergraph-symmetry/Faross/Main.lean#L21) · [Verification](../../lean/complete-hypergraph-symmetry/verification.txt)

**On this page**  [Question](#question) · [Answer](#answer) · [Proof idea](#proof-idea) · [Prior work](#prior-work) · [Lean verification](#lean-verification) · [Credits and history](#credits-and-history)

## Question

A directed edge usually joins one vertex to another. Here an edge can go from **any subset of vertices to any other subset**, including the empty set and the source itself. The complete directed hypergraph has exactly one edge (X, Y) for every ordered pair of subsets of V.

Nicolas Faross asked which quantum symmetries this structure admits in [*Quantum automorphism groups of hypergraphs*, Canadian Mathematical Communications, Question 6.1 (2026)](https://www.cambridge.org/core/journals/canadian-mathematical-communications/article/quantum-automorphism-groups-of-hypergraphs/449522C093620D1D7046B6CC81EC6CC6#question1). The same question appears as [Question 6.2 in arXiv v2](https://arxiv.org/pdf/2405.09894v2#page=46) and [Question 9.1.2 in his dissertation](https://publikationen.sulb.uni-saarland.de/bitstream/20.500.11880/40196/1/dissertation.pdf#page=119).

## Answer

The source and range conditions together force all the generators to commute. Every permutation of V is possible and determines the action on the edges uniquely. Thus the group is S<sub>V</sub>, which is strictly smaller than the quantum permutation group S<sub>V</sub>⁺ precisely when V has at least four elements.

The same argument gives a general result. If no two edges have the same ordered pair of source and range, and every ordered pair of vertices x, y has an edge ({x}, {y}), then the quantum automorphism group is the classical automorphism group.

## Proof idea

A magic unitary is a square matrix of projections in a unital C∗-algebra whose rows and columns each sum to the identity. Write u and v for the vertex and edge matrices u<sub>V</sub> and u<sub>E</sub> of Faross’s Definition 3.4. The incidence matrices A<sub>s</sub> and A<sub>r</sub> record membership in the source and range of each edge. The defining equations are

> A<sub>s</sub> v = u A<sub>s</sub> &nbsp; and &nbsp; A<sub>r</sub> v = u A<sub>r</sub>.

1. **Use a single edge to compare any two vertex entries.** Choose x and y and take the edge f = ({x}, {y}). By the source equation, u<sub>ix</sub> is the sum of v<sub>gf</sub> over edges g whose source contains i. By the range equation, u<sub>jy</sub> is the sum over edges g whose range contains j. Both sums use the *same column* f. Entries in one column are pairwise orthogonal projections, so the two sums commute. This works for every i, j, x and y. This is the same-column argument of [Faross, Lemma 4.2](https://doi.org/10.4153/S2976859426100046), applied to the singleton edge.
2. **Recover the edge action.** For a fixed column f, each vertex gives two membership tests, one for the source and one for the range. Each test is known from u. Multiply the tests that match an edge g and the complements of those that do not. This selects exactly v<sub>gf</sub>, since no other edge has the same source and range. Thus all generators commute.
3. **Identify the group.** Every permutation of the vertices sends (X, Y) to the pair of their images. This gives all the classical symmetries. The [universal property](../../lean/complete-hypergraph-symmetry/Faross/Complete.lean) identifies the algebra with functions on the symmetric group, and the proof checks that the comultiplication agrees with its group law.
4. **Compare with the quantum permutation group.** Magic unitaries of size at most three have commuting entries. From size four on, two noncommuting projections give a counterexample for the unrestricted quantum permutation group.

## Prior work

* **Definitions and method.** In the [journal version](https://doi.org/10.4153/S2976859426100046), Faross gives the key same-column argument for directed graphs in Lemma 4.2. Theorem 3.16 gives generation by the vertex entries when there are no repeated edges, and Proposition 3.8 identifies the classical automorphisms. The corresponding numbers in [arXiv v2](https://arxiv.org/abs/2405.09894v2) are Lemma 4.2, Theorem 3.19 and Proposition 3.9.
* **Earlier cases.** [Julien Bichon, p. 7](https://arxiv.org/pdf/math/9902029#page=7), treats the complete directed graph with loops in his graph model. [Shuzhou Wang, following Theorem 3.1](https://arxiv.org/pdf/math/9807091#page=9), gives the threshold for quantum permutations.
* **Contribution here.** Applying the same-column argument to singleton pairs settles the complete hypergraph question and gives the general statement above. The Lean proof also constructs the universal algebra. The [PaperLib contributors’ work on simple graphs](https://github.com/google-deepmind/formal-papers/blob/bad099820035dac0f20e8ee86ef297a3174c1c3e/PaperLib/Combinatorics/SimpleGraph/QuantumAutomorphism.lean) was consulted as related work. No code was taken from it.

## Lean verification

[LaTeX source](paper/complete-hypergraph-symmetry.tex) · [Proof-to-Lean map](paper/literature-links.jsonl) · [Lean project](../../lean/complete-hypergraph-symmetry/)

The [Lean statement](../../lean/complete-hypergraph-symmetry/Faross/Statement.lean) uses the [two incidence relations](../../lean/complete-hypergraph-symmetry/Faross/Defs.lean).

<details>
<summary>Read the Lean statement</summary>

```lean
def Answer : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V],
    (Hypergraph.complete V).IsUniversal.{u, w} (symV V) (symE V) ∧
    (Hypergraph.complete V).AutPlusIso (symmetricQG V) (symV V) (symE V) ∧
    (Hypergraph.complete V).ClassicalSolutions.{w} ∧
    (∃ Θ : (Hypergraph.complete V).Aut ≃* Equiv.Perm V, ∀ g, Θ g = g.1.1) ∧
    InclusionInSymmetricPlus V
```

</details>

The five clauses cover the universal property of the function algebra on the symmetric group, its identification as a quantum group, commutativity and edge determination, the ordinary automorphism group, and the precise threshold for equality with the quantum permutation group. They apply even to the empty vertex set.

- [`Faross.answer`](../../lean/complete-hypergraph-symmetry/Faross/Main.lean#L21) · `Answer`
- [`Faross.general_answer`](../../lean/complete-hypergraph-symmetry/Faross/Main.lean#L36) · the general form for hypergraphs without multi-edges
- [`Faross.universal_exists`](../../lean/complete-hypergraph-symmetry/Faross/Main.lean#L44) · Faross’s universal C∗-algebra exists for every finite hypergraph

**Modelling.** Lean constructs the universal algebra and proves its universal property among unital C∗-algebras. The comultiplication takes values in the algebraic tensor product. This is the C∗-tensor product here, because the algebras are finite-dimensional. For the quantum permutation group in the last clause only the C∗-algebra and its generators are used.

The proofs depend only on `propext`, `Classical.choice` and `Quot.sound`. The project pins Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. From the repository root, run

```sh
cd lean/complete-hypergraph-symmetry
lake exe cache get
lake build
lake env lean Verify.lean
```

The [verification receipt](../../lean/complete-hypergraph-symmetry/verification.txt) records the source hashes, axiom checks and kernel replay.

## Credits and history

**Review record** · [What the checks cover](../../docs/verification.md#reading-the-review-record)

- **Formal statement.** The Lean statement uses both source and range incidence for every ordered pair of subsets, including the empty set.
- **Proof and sources.** Claude Code and OpenAI Codex checked the application of Faross’s result. The [comparison](#prior-work) identifies the step supplied by the source.
- **Human review.** No independent human review of the statement or proof is documented.

[Original entry](https://github.com/pietrobogani/solved-conjectures/commit/76e9d2d463272083686e1ea1362a02dfadecf4a7) · 23 December 2026

**26 December 2026.** The revised note explains how the vertex permutation determines the action on every directed edge. The Lean proof is unchanged.

Pietro Bogani initiated and directed the project. OpenAI Codex (GPT-6.3 Astra) identified the application, and Claude Code (Opus 5.6) and Codex checked it. Claude Code (Opus 5.6 and Sonnet 5.6) and OpenAI Batch (GPT-6.2 Sol) wrote the Lean proof. The argument and formal proof are AI-generated and have not undergone journal peer review.
