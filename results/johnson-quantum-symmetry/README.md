[← All results](../../README.md) · Graphs and symmetry

# Quantum symmetry of Johnson graphs

**Only complete graphs on at least four vertices and the octahedron have quantum symmetry** among Johnson graphs. In particular, J(6, 3) has no quantum symmetry.

[Question after Table 2](https://arxiv.org/pdf/1906.06537#page=5) · [PDF · 5 pp.](paper/johnson-quantum-symmetry.pdf) · [Lean proof](../../lean/johnson-quantum-symmetry/JohnsonQuantum/Main.lean#L36) · [Verification](../../lean/johnson-quantum-symmetry/verification.txt)

**On this page**  [Question](#question) · [Answer](#answer) · [Proof idea](#proof-idea) · [Prior work](#prior-work) · [Lean verification](#lean-verification) · [Credits and history](#credits-and-history)

## Question

Imagine all the teams of size *k* you can form from *n* people. Connect two teams if one can be obtained from the other by swapping one member. The resulting graph is the **Johnson graph J(n, k)**. For example, J(6, 3) has 20 vertices, one for each three-person team drawn from six people.

An ordinary symmetry permutes the teams while preserving who is connected to whom. A quantum symmetry allows projections in place of the zeros and ones of a permutation matrix. Can this freedom produce genuinely new symmetries?

Simon Schmidt asks about J(6, 3) and the general family for k ≥ 3 [after Table 2, p. 5](https://arxiv.org/pdf/1906.06537#page=5) of [*On the quantum symmetry of distance-transitive graphs* (2020)](https://doi.org/10.1016/j.aim.2020.107150) and in his [thesis, §8.2(ii), printed p. 132](https://d-nb.info/1216104816/34#page=142). His [Theorem 4.13, §4.3, p. 21](https://arxiv.org/pdf/1906.06537#page=21) settles k = 2 for n ≥ 5. Moritz Weber also lists J(6, 3) in [*Quantum Permutation Matrices*, §3.3, before Problem 3.8](https://link.springer.com/article/10.1007/s11785-023-01335-x). The other graphs there are separate questions.

## Answer

**Quantum symmetry for 1 ≤ k ≤ n − 1**

| Parameters | Graph | Result |
| --- | --- | --- |
| n ≥ 4 and either k = 1 or k = n − 1 | Complete graph on n vertices | Yes |
| n = 4 and k = 2 | Octahedron, with six vertices | Yes |
| All other cases | Includes J(6, 3) | No |

A **magic unitary** is a square matrix of projections in a unital C∗-algebra in which each row and column sums to the identity. Write A for Schmidt’s adjacency matrix ε. A graph with this matrix has quantum symmetry if some magic unitary u satisfies uA = Au and has two entries that do not commute. The Lean proof uses this characterization for arbitrary unital C∗-algebras. This is [Banica’s graph model](https://arxiv.org/abs/math/0311402), with the terminology of Banica and Bichon as in [Schmidt, Definitions 2.16 and 2.18](https://arxiv.org/pdf/1906.06537#page=8).

## Proof idea

The hard direction is to prove that every pair of entries commutes when n ≥ 5 and 2 ≤ k ≤ n − 2. Here is the route used in the [formal proof](../../lean/johnson-quantum-symmetry/JohnsonQuantum/Core.lean).

1. **Recover intersections.** The distance between two teams is the number of people one must replace. A magic unitary preserving adjacency also preserves distances ([Schmidt, Lemma 3.2](https://arxiv.org/pdf/1906.06537#page=9)), so it preserves the size of every intersection.
2. **Pass from teams to people.** The [compression argument](../../lean/johnson-quantum-symmetry/JohnsonQuantum/Compress.lean) constructs an n × n matrix w of self-adjoint entries. For a fixed team y and person j, let q<sub>j</sub>(y) be the sum of u<sub>yx</sub> over teams x containing j. This membership projection equals the sum of w<sub>ij</sub> over people i in y. For fixed y these sums are commuting projections. Comparing teams and summing the resulting identities gives (2k − n)(a − a²) = 0 for each entry a of w.
3. **Prove commutativity.** When [n ≠ 2k](../../lean/johnson-quantum-symmetry/JohnsonQuantum/Uneven.lean), this identity makes each entry a projection, and the other relations force commutation. When [n = 2k ≥ 6](../../lean/johnson-quantum-symmetry/JohnsonQuantum/Even.lean), the coefficient vanishes. Instead, subtract 1/n times the identity from each entry. Relations in small rectangular blocks first force the squares to commute with every entry. A sum of positive terms built from commutators then vanishes, forcing the commutators themselves to vanish. A crucial factor is (k − 1)² − 1, which vanishes for the exceptional octahedron.
4. **Recover the original entries.** Knowing which people belong to a team identifies it uniquely. Products of the corresponding membership projections and their complements recover each entry of u. They therefore commute.

For the [positive cases](../../lean/johnson-quantum-symmetry/JohnsonQuantum/Examples.lean), two symmetries that swap disjoint sets of vertices allow two noncommuting projections to be inserted into the matrix. On the octahedron, for example, interchange the ends of two different opposite pairs independently. [At most three vertices](../../lean/johnson-quantum-symmetry/JohnsonQuantum/Small.lean) always force commuting entries.

### Further results in the Lean project

For n ≥ 5 and 2 ≤ r ≤ n − 2, consider a graph on the r-element subsets whose adjacency depends only on intersection size. If the eigenvalue on the first harmonic space differs from those on all higher harmonic spaces, the graph has no quantum symmetry. Its ordinary automorphism group is S<sub>n</sub> for n ≠ 2r and S<sub>n</sub> × ℤ/2 for n = 2r, with the extra symmetry given by complementation.

The proof checks the eigenvalue condition for Kneser graphs K(n, r) with n > 2r ≥ 4. These graphs and their complements have no quantum symmetry. The Johnson classification bypasses the eigenvalue condition entirely. The ordinary automorphism group theorems use that condition. The formalization does not construct the compact quantum group itself.

## Prior work

* **Earlier cases.** [Schmidt, §§4.1 and 4.3](https://arxiv.org/pdf/1906.06537) treats Johnson and Kneser graphs on pairs for n ≥ 5 and the odd graphs K(2k − 1, k − 1). The positive criterion using disjoint automorphisms is [Schmidt’s Theorem 2.2](https://arxiv.org/pdf/1810.11284#page=5). For complete graphs the threshold follows from [Shuzhou Wang’s quantum permutation groups](https://arxiv.org/pdf/math/9807091#page=9).
* **The special case J(6, 3).** Z. He, [*Quantum rigidity of the Johnson graph J(6,3)*, version 1.0, Zenodo (2026)](https://doi.org/10.5281/zenodo.24699582), claimed this case earlier. Zenodo removed the record. We could verify its bibliographic details but could not inspect the proof. We make no priority claim for this case.
* **Contribution here.** The result covers the full family, including every balanced case n = 2k. The formalization produced a shorter proof of the balanced case that avoids the original moment calculations. Our literature review was partial.

## Lean verification

[LaTeX source](paper/johnson-quantum-symmetry.tex) · [Proof-to-Lean map](paper/literature-links.jsonl) · [Lean project](../../lean/johnson-quantum-symmetry/)

The [Lean statement](../../lean/johnson-quantum-symmetry/JohnsonQuantum/Statement.lean) fixes the classification. The excerpt below omits the symmetry and looplessness proofs in the graph definition.

**Verification history.** The [source comment](../../lean/johnson-quantum-symmetry/JohnsonQuantum/Statement.lean#L11) now points to the question after Table 2. The [December build receipt](../../lean/johnson-quantum-symmetry/verification.txt) records the hash of the earlier file. Only that comment changed.

<details>
<summary>Read the Lean statement</summary>

```lean
structure IsMagicUnitary {V B : Type*} [Fintype V] [CStarAlgebra B] (u : Matrix V V B) : Prop where
  proj : ∀ x y, IsStarProjection (u x y)
  row_sum : ∀ x, ∑ y, u x y = 1
  col_sum : ∀ y, ∑ x, u x y = 1

def HasQuantumSymmetry {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (B : Type w) (_ : CStarAlgebra B) (u : Matrix V V B),
    IsMagicUnitary u ∧ u * G.adjMatrix B = G.adjMatrix B * u ∧
      ∃ x y z t, ¬ Commute (u x y) (u z t)

def johnson (n k : ℕ) : SimpleGraph {s : Finset (Fin n) // s.card = k} where
  Adj x y := (x.1 ∩ y.1).card + 1 = k

def Classification : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 1 ≤ n →
    (HasQuantumSymmetry.{w} (johnson n k) ↔ (4 ≤ n ∧ (k = 1 ∨ k + 1 = n)) ∨ (n = 4 ∧ k = 2))
```

</details>

The proof holds for C∗-algebras in every universe `Type w`.

- [`JohnsonQuantum.classification`](../../lean/johnson-quantum-symmetry/JohnsonQuantum/Main.lean#L36) · `Classification`
- [`JohnsonQuantum.hasQuantumSymmetry_johnson_iff`](../../lean/johnson-quantum-symmetry/JohnsonQuantum/Main.lean#L19) · the same equivalence for all `n` and `k`
- [`JohnsonQuantum.not_hasQuantumSymmetry_johnson_six_three`](../../lean/johnson-quantum-symmetry/JohnsonQuantum/Main.lean#L39) · the case `J(6, 3)`
- [`JohnsonQuantum.theorem_E`](../../lean/johnson-quantum-symmetry/JohnsonQuantum/TheoremE.lean#L445) · the general form
- [`JohnsonQuantum.automorphism_iff`](../../lean/johnson-quantum-symmetry/JohnsonQuantum/Automorphism.lean#L485) · its automorphisms
- [`JohnsonQuantum.aut_mulEquiv`](../../lean/johnson-quantum-symmetry/JohnsonQuantum/Automorphism.lean#L539), [`JohnsonQuantum.aut_mulEquiv_balanced`](../../lean/johnson-quantum-symmetry/JohnsonQuantum/Automorphism.lean#L549) · its automorphism group, with the natural map
- [`JohnsonQuantum.not_hasQuantumSymmetry_kneser`](../../lean/johnson-quantum-symmetry/JohnsonQuantum/Kneser.lean#L131) · the Kneser graphs
- [`JohnsonQuantum.hasQuantumSymmetry_compl_iff`](../../lean/johnson-quantum-symmetry/JohnsonQuantum/Kneser.lean#L178) · complements
- [`JohnsonQuantum.commute_of_loc_inter`](../../lean/johnson-quantum-symmetry/JohnsonQuantum/Core.lean#L69) · preservation of intersection sizes forces commuting entries
- [`JohnsonQuantum.hasQuantumSymmetry_of_disjoint_involutions`](../../lean/johnson-quantum-symmetry/JohnsonQuantum/Examples.lean#L75) · the positive criterion

The identities in the balanced case are checked inside Lean. The generation scripts mentioned in the source comments are unnecessary for replay.

The checked results depend only on `propext`, `Classical.choice` and `Quot.sound`. The project pins Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. From the repository root, run

```sh
cd lean/johnson-quantum-symmetry
lake exe cache get
lake build
lake env lean Verify.lean
```

The [verification receipt](../../lean/johnson-quantum-symmetry/verification.txt) records the source hashes, axiom checks and kernel replay.

## Credits and history

**Review record** · [What the checks cover](../../docs/verification.md#reading-the-review-record)

- **Formal statement.** The Lean classification covers 1 ≤ k < n. The question after Table 2 concerns J(6, 3) and the larger family.
- **Proof and sources.** GPT-6.3 Astra reviewed the original argument. AI reviewers also checked the shorter proof against Schmidt’s earlier cases.
- **Human review.** No independent human review of the statement or proof is documented.

[Original entry](https://github.com/pietrobogani/solved-conjectures/commit/76e9d2d463272083686e1ea1362a02dfadecf4a7) · 23 December 2026

**26 December 2026.** The revised note explains the two-row argument for teams of size n/2. The Lean proof is unchanged.

Pietro Bogani initiated and directed the project. Claude Code (Opus 5.6) developed the original mathematical argument, which GPT-6.3 Astra reviewed. Claude Code (Opus 5.6 and Sonnet 5.6) found the shorter route and wrote the Lean proof. The argument and formal proof are AI-generated and have not undergone journal peer review.
