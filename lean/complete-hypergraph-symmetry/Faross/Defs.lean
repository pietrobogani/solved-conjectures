import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Algebra.Star.TensorProduct
import Mathlib.Algebra.Star.Unitary
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Topology.Algebra.StarSubalgebra

/-!
# Hypergraphs and their quantum automorphism groups: definitions

Source: N. Faross, *Quantum automorphism groups of hypergraphs*, arXiv:2405.09894v2.
The definition numbers below are those of that version.

The C⋆-algebra `C(Aut⁺(Γ))` of Def. 3.5 is described by its universal property
(`Hypergraph.IsUniversal`): it carries the relations, and for every unital C⋆-algebra carrying them
there is exactly one unital ⋆-homomorphism from it matching the generators.
-/

open scoped TensorProduct

namespace Faross

universe u w

/-! ## Hypergraphs -/

/-- Def. 2.6. A directed hypergraph with vertex set `V` and edge set `E`. Every edge has a source
set and a range set, both possibly empty. Multi-edges are allowed. -/
structure Hypergraph (V E : Type*) where
  /-- source map -/
  s : E → Finset V
  /-- range map -/
  r : E → Finset V

/-- Def. 2.21. A magic unitary: a square matrix of projections in a unital C⋆-algebra whose rows
and columns sum to `1`. -/
structure IsMagicUnitary {X A : Type*} [Fintype X] [CStarAlgebra A] (p : Matrix X X A) : Prop where
  idem : ∀ i j, p i j * p i j = p i j
  selfAdjoint : ∀ i j, star (p i j) = p i j
  row_sum : ∀ i, ∑ j, p i j = 1
  col_sum : ∀ j, ∑ i, p i j = 1

namespace Hypergraph

variable {V E : Type*}

/-- Def. 2.7. The source incidence matrix `A_s`, a complex `V × E` matrix. -/
def sourceMatrix [DecidableEq V] (Γ : Hypergraph V E) : Matrix V E ℂ :=
  .of fun v e => if v ∈ Γ.s e then 1 else 0

/-- Def. 2.7. The range incidence matrix `A_r`. -/
def rangeMatrix [DecidableEq V] (Γ : Hypergraph V E) : Matrix V E ℂ :=
  .of fun v e => if v ∈ Γ.r e then 1 else 0

/-- Def. 3.5. The defining relations of `C(Aut⁺(Γ))`: `u_V` and `u_E` are magic unitaries (1), and
`A_s u_E = u_V A_s`, `A_r u_E = u_V A_r` (2). -/
structure Rel [Fintype V] [DecidableEq V] [Fintype E] (Γ : Hypergraph V E) {A : Type*}
    [CStarAlgebra A] (uV : Matrix V V A) (uE : Matrix E E A) : Prop where
  vertex : IsMagicUnitary uV
  edge : IsMagicUnitary uE
  source : Γ.sourceMatrix.map (algebraMap ℂ A) * uE = uV * Γ.sourceMatrix.map (algebraMap ℂ A)
  range : Γ.rangeMatrix.map (algebraMap ℂ A) * uE = uV * Γ.rangeMatrix.map (algebraMap ℂ A)

/-- Def. 3.5. `(A, uV, uE)` is the universal unital C⋆-algebra of the relations `Rel`, tested on
all unital C⋆-algebras in `Type w` (the zero algebra included) and unital ⋆-homomorphisms. -/
def IsUniversal [Fintype V] [DecidableEq V] [Fintype E] (Γ : Hypergraph V E) {A : Type u}
    [CStarAlgebra A] (uV : Matrix V V A) (uE : Matrix E E A) : Prop :=
  Γ.Rel uV uE ∧
    ∀ (B : Type w) [CStarAlgebra B] (qV : Matrix V V B) (qE : Matrix E E B), Γ.Rel qV qE →
      ∃! φ : A →⋆ₐ[ℂ] B, (∀ x y, φ (uV x y) = qV x y) ∧ (∀ e f, φ (uE e f) = qE e f)

/-- Def. 3.5 (1), (2) entrywise (Remark 3.6), source relation. -/
theorem source_relation_iff [Fintype V] [DecidableEq V] [Fintype E] (Γ : Hypergraph V E)
    {A : Type*} [CStarAlgebra A] (uV : Matrix V V A) (uE : Matrix E E A) :
    Γ.sourceMatrix.map (algebraMap ℂ A) * uE = uV * Γ.sourceMatrix.map (algebraMap ℂ A) ↔
      ∀ v e, ∑ f with v ∈ Γ.s f, uE f e = ∑ w ∈ Γ.s e, uV v w := by
  simp [← Matrix.ext_iff, Matrix.mul_apply, sourceMatrix, Finset.sum_filter,
    apply_ite (algebraMap ℂ A)]

/-- Remark 3.6, range relation. -/
theorem range_relation_iff [Fintype V] [DecidableEq V] [Fintype E] (Γ : Hypergraph V E)
    {A : Type*} [CStarAlgebra A] (uV : Matrix V V A) (uE : Matrix E E A) :
    Γ.rangeMatrix.map (algebraMap ℂ A) * uE = uV * Γ.rangeMatrix.map (algebraMap ℂ A) ↔
      ∀ v e, ∑ f with v ∈ Γ.r f, uE f e = ∑ w ∈ Γ.r e, uV v w := by
  simp [← Matrix.ext_iff, Matrix.mul_apply, rangeMatrix, Finset.sum_filter,
    apply_ite (algebraMap ℂ A)]

/-- Def. 3.1 (with the evident misprint in the second condition corrected). The classical
automorphism group of `Γ`, inside `S_V × S_E`. -/
def Aut [DecidableEq V] (Γ : Hypergraph V E) : Subgroup (Equiv.Perm V × Equiv.Perm E) where
  carrier := {g | ∀ e, (Γ.s e).image g.1 = Γ.s (g.2 e) ∧ (Γ.r e).image g.1 = Γ.r (g.2 e)}
  one_mem' := by intro e; simp
  mul_mem' := by
    intro a b ha hb e
    have h1 := hb e
    have h2 := ha (b.2 e)
    simp only [Prod.fst_mul, Prod.snd_mul, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [← Finset.image_image, ← Finset.image_image, h1.1, h1.2]
    exact h2
  inv_mem' := by
    intro a ha e
    have h := ha (a.2⁻¹ e)
    rw [show a.2 (a.2⁻¹ e) = e from a.2.apply_symm_apply e] at h
    simp only [Prod.fst_inv, Prod.snd_inv]
    rw [← h.1, ← h.2, Finset.image_image, Finset.image_image]
    rw [show ⇑a.1⁻¹ ∘ ⇑a.1 = id from funext a.1.symm_apply_apply]
    simp

instance [Fintype V] [DecidableEq V] [Fintype E] (Γ : Hypergraph V E) :
    DecidablePred (· ∈ Γ.Aut) := fun g =>
  inferInstanceAs (Decidable
    (∀ e, (Γ.s e).image g.1 = Γ.s (g.2 e) ∧ (Γ.r e).image g.1 = Γ.r (g.2 e)))

/-- Def. 6.1. The complete hypergraph on `V`: one edge `(X, Y)` for every pair of subsets, with
source `X` and range `Y`. -/
def complete (V : Type*) : Hypergraph V (Finset V × Finset V) where
  s e := e.1
  r e := e.2

end Hypergraph

/-- Def. 2.22. `(A, p)` is `C(S_X⁺)` with its canonical magic unitary: the universal unital
C⋆-algebra generated by the entries of one magic unitary over `X`. -/
def IsUniversalMagic {X : Type*} [Fintype X] {A : Type u} [CStarAlgebra A]
    (p : Matrix X X A) : Prop :=
  IsMagicUnitary p ∧
    ∀ (B : Type w) [CStarAlgebra B] (q : Matrix X X B), IsMagicUnitary q →
      ∃! φ : A →⋆ₐ[ℂ] B, ∀ i j, φ (p i j) = q i j

/-! ## Compact matrix quantum groups -/

/-- Def. 2.15, for a comultiplication with values in the algebraic tensor product `A ⊗[ℂ] A`.
When `A` is finite-dimensional, as in all the statements of this project, this is the C⋆-tensor
product, and the definition is exactly Def. 2.15. -/
structure MatrixQG (A : Type*) [CStarAlgebra A] (n : Type*) [Fintype n] [DecidableEq n] where
  /-- fundamental matrix -/
  mat : Matrix n n A
  generates : (StarAlgebra.adjoin ℂ {a : A | ∃ i j, a = mat i j}).topologicalClosure = ⊤
  unitary : mat ∈ unitary (Matrix n n A)
  conj_invertible : IsUnit (mat.map star)
  /-- comultiplication -/
  Δ : A →⋆ₐ[ℂ] A ⊗[ℂ] A
  Δ_mat : ∀ i j, Δ (mat i j) = ∑ k, mat i k ⊗ₜ[ℂ] mat k j

/-- Def. 2.17 (3). An isomorphism of compact quantum groups: a unital ⋆-isomorphism of the
C⋆-algebras that intertwines the comultiplications. The sizes of the fundamental matrices may
differ. -/
structure MatrixQG.Iso {A B m n : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (G : MatrixQG A m) (H : MatrixQG B n) where
  toEquiv : A ≃⋆ₐ[ℂ] B
  comul : ∀ a, Algebra.TensorProduct.map (toEquiv : A →ₐ[ℂ] B) (toEquiv : A →ₐ[ℂ] B) (G.Δ a) =
    H.Δ (toEquiv a)

end Faross
