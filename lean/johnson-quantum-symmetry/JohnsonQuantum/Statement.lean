import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# Quantum symmetry of Johnson graphs: the statement

A finite graph has quantum symmetry when the algebra of its quantum automorphism group is
noncommutative, that is, when some unital C⋆-algebra carries a magic unitary that commutes
with the adjacency matrix and has two noncommuting entries.

Question: S. Schmidt, "On the quantum symmetry of distance-transitive graphs", arXiv:1906.06537, p. 5, after Table 2.
-/

namespace JohnsonQuantum

universe w

/-- A *magic unitary*: a square matrix of projections in a unital C⋆-algebra in which every row
and every column sums to `1`. -/
structure IsMagicUnitary {V B : Type*} [Fintype V] [CStarAlgebra B] (u : Matrix V V B) : Prop where
  proj : ∀ x y, IsStarProjection (u x y)
  row_sum : ∀ x, ∑ y, u x y = 1
  col_sum : ∀ y, ∑ x, u x y = 1

open Classical in
/-- `G` has *quantum symmetry*: some magic unitary over some unital C⋆-algebra (in `Type w`)
commutes with the adjacency matrix of `G` and has two entries that do not commute. -/
def HasQuantumSymmetry {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (B : Type w) (_ : CStarAlgebra B) (u : Matrix V V B),
    IsMagicUnitary u ∧ u * G.adjMatrix B = G.adjMatrix B * u ∧
      ∃ x y z t, ¬ Commute (u x y) (u z t)

/-- The Johnson graph `J(n, k)`: the `k`-subsets of an `n`-set, adjacent when they share exactly
`k - 1` elements. -/
def johnson (n k : ℕ) : SimpleGraph {s : Finset (Fin n) // s.card = k} where
  Adj x y := (x.1 ∩ y.1).card + 1 = k
  symm := ⟨fun x y h => by rwa [Finset.inter_comm]⟩
  loopless := ⟨fun x h => by rw [Finset.inter_self, x.2] at h; omega⟩

/-- The classification: for `1 ≤ k ≤ n - 1`, the Johnson graph `J(n, k)` has quantum symmetry
exactly when it is a complete graph on at least four vertices (`k = 1` or `k = n - 1`, `n ≥ 4`)
or the octahedron `J(4, 2)`. -/
def Classification : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 1 ≤ n →
    (HasQuantumSymmetry.{w} (johnson n k) ↔ (4 ≤ n ∧ (k = 1 ∨ k + 1 = n)) ∨ (n = 4 ∧ k = 2))

end JohnsonQuantum
