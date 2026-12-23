import Faross.ClassicalQG

/-!
# The statements to be proved

Question 6.2 of N. Faross, *Quantum automorphism groups of hypergraphs* (arXiv:2405.09894v2),
asks for the quantum automorphism group `Aut⁺(Γ)` of the complete hypergraph (Def. 6.1). The
answer is the classical symmetric group `S_V`. This file states that answer (`Answer`), the general
form for hypergraphs without multi-edges containing all edges `({x}, {y})` (`GeneralAnswer`), and
the existence of `C(Aut⁺(Γ))` for every finite hypergraph (`UniversalExists`).
It contains statements only.
-/

namespace Faross

universe u w

namespace Hypergraph

/-- For every model `(A, uV, uE)` of `C(Aut⁺(Γ))` (Def. 3.5): `(A, uV ⊕ uE)` is a compact matrix
quantum group in exactly one way, and it is isomorphic (Def. 2.17 (3)) to the quantum group `H`
with algebra `C`, by a map sending the generators `uV`, `uE` to `cV`, `cE`. -/
def AutPlusIso {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (Γ : Hypergraph V E) {C : Type u} [CStarAlgebra C] {n : Type u} [Fintype n] [DecidableEq n]
    (H : MatrixQG C n) (cV : Matrix V V C) (cE : Matrix E E C) : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (uV : Matrix V V A) (uE : Matrix E E A),
    Γ.IsUniversal.{u, u} uV uE →
      ∃ G : MatrixQG A (V ⊕ E), G.mat = Matrix.fromBlocks uV 0 0 uE ∧
        (∀ G' : MatrixQG A (V ⊕ E), G'.mat = Matrix.fromBlocks uV 0 0 uE → G' = G) ∧
        ∃ Φ : G.Iso H, (∀ x y, Φ.toEquiv (uV x y) = cV x y) ∧ ∀ e f, Φ.toEquiv (uE e f) = cE e f

/-- In every C⋆-algebra carrying the relations of Def. 3.5, all generators commute, and the vertex
matrix determines the edge matrix. -/
def ClassicalSolutions {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (Γ : Hypergraph V E) : Prop :=
  ∀ (B : Type w) [CStarAlgebra B] (qV : Matrix V V B) (qE : Matrix E E B), Γ.Rel qV qE →
    (∀ x y x' y', Commute (qV x y) (qV x' y')) ∧
    (∀ x y e f, Commute (qV x y) (qE e f)) ∧
    (∀ e f e' f', Commute (qE e f) (qE e' f')) ∧
    ∀ qE' : Matrix E E B, Γ.Rel qV qE' → qE' = qE

end Hypergraph

/-- The inclusion `Aut⁺(Γ) ≤ S_V⁺` for the complete hypergraph: models of `C(S_V⁺)` exist, and for
each model `(P, p)` and each model `(A, uV, uE)` of `C(Aut⁺(Γ))` there is exactly one unital
⋆-homomorphism `P → A` with `p ↦ uV`; it is onto, and it is injective exactly when `|V| ≤ 3`. -/
def InclusionInSymmetricPlus (V : Type u) [Fintype V] [DecidableEq V] : Prop :=
  (∃ (P : Type u) (_ : CStarAlgebra P) (p : Matrix V V P), IsUniversalMagic.{u, u} p) ∧
  ∀ (P A : Type u) [CStarAlgebra P] [CStarAlgebra A] (p : Matrix V V P)
    (uV : Matrix V V A) (uE : Matrix (Finset V × Finset V) (Finset V × Finset V) A),
    IsUniversalMagic.{u, u} p → (Hypergraph.complete V).IsUniversal.{u, u} uV uE →
      ∃ π : P →⋆ₐ[ℂ] A, (∀ x y, π (p x y) = uV x y) ∧
        (∀ π' : P →⋆ₐ[ℂ] A, (∀ x y, π' (p x y) = uV x y) → π' = π) ∧
        Function.Surjective π ∧ (Function.Injective π ↔ Fintype.card V ≤ 3)

/-- **Answer to Question 6.2: `Aut⁺` of the complete hypergraph on `V` is `S_V`.** For every
finite set `V`, the empty set included:
(i) `C(S_V)` with `u_vw(σ) = δ_{v, σ w}` and the induced edge matrix is `C(Aut⁺)`;
(ii) every model of `C(Aut⁺)` is, as a compact quantum group, the symmetric group `S_V`;
(iii) all generators commute in every C⋆-algebra, and the vertex matrix determines the edge matrix;
(iv) the classical automorphism group is `S_V`, acting on vertices;
(v) the inclusion `Aut⁺ ≤ S_V⁺` is proper exactly when `|V| ≥ 4`. -/
def Answer : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V],
    (Hypergraph.complete V).IsUniversal.{u, w} (symV V) (symE V) ∧
    (Hypergraph.complete V).AutPlusIso (symmetricQG V) (symV V) (symE V) ∧
    (Hypergraph.complete V).ClassicalSolutions.{w} ∧
    (∃ Θ : (Hypergraph.complete V).Aut ≃* Equiv.Perm V, ∀ g, Θ g = g.1.1) ∧
    InclusionInSymmetricPlus V

/-- **General form (Prop. D(a)).** Let `Γ` have no multi-edges (Def. 2.9) and an edge with source
`{x}` and range `{y}` for all vertices `x`, `y`. Then `Aut⁺(Γ)` is the classical group `Aut(Γ)`:
(i) `C(Aut(Γ))` with its canonical matrices is `C(Aut⁺(Γ))`;
(ii) every model of `C(Aut⁺(Γ))` is, as a compact quantum group, `Aut(Γ)`;
(iii) all generators commute in every C⋆-algebra, and the vertex matrix determines the edge
matrix. -/
def GeneralAnswer : Prop :=
  ∀ (V E : Type u) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (Γ : Hypergraph V E),
    Function.Injective (fun e => (Γ.s e, Γ.r e)) →
    (∀ x y : V, ∃ e, Γ.s e = {x} ∧ Γ.r e = {y}) →
      Γ.IsUniversal.{u, w} Γ.autV Γ.autE ∧
      Γ.AutPlusIso Γ.autQG Γ.autV Γ.autE ∧
      Γ.ClassicalSolutions.{w}

/-- `C(Aut⁺(Γ))` of Def. 3.5 exists for every finite hypergraph. -/
def UniversalExists : Prop :=
  ∀ (V E : Type u) [Fintype V] [DecidableEq V] [Fintype E] (Γ : Hypergraph V E),
    ∃ (A : Type u) (_ : CStarAlgebra A) (uV : Matrix V V A) (uE : Matrix E E A),
      Γ.IsUniversal.{u, u} uV uE

end Faross
