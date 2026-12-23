import Faross.Edge
import Faross.Lift

/-!
# The complete hypergraph

`C(S_V)` is the universal C⋆-algebra of Def. 3.5 for the complete
hypergraph on `V`, and the classical automorphism group of that hypergraph is `S_V`.
-/

namespace Faross

universe u w

/-- `C(S_V)`, with `u_vw(σ) = δ_{v, σ w}` and the induced edge matrix, is the universal C⋆-algebra
of Def. 3.5 for the complete hypergraph on `V`. -/
theorem complete_isUniversal (V : Type u) [Fintype V] [DecidableEq V] :
    (Hypergraph.complete V).IsUniversal.{u, w} (symV V) (symE V) := by
  refine ⟨Hypergraph.rel_symV_symE V, fun B _ qV qE h => ?_⟩
  have hinj : Function.Injective fun e : Finset V × Finset V =>
      ((Hypergraph.complete V).s e, (Hypergraph.complete V).r e) := fun _ _ he => he
  have hc := h.commute_vertex fun x y => ⟨({x}, {y}), rfl, rfl⟩
  obtain ⟨φ, hφ, huniq⟩ := lift_perm qV h.vertex hc
  have hV : (symV V).map φ = qV := Matrix.ext hφ
  have h' : (Hypergraph.complete V).Rel qV ((symE V).map φ) :=
    hV ▸ (Hypergraph.rel_symV_symE V).map φ
  have hE : (symE V).map φ = qE := h.edge_unique h' hinj
  exact ⟨φ, ⟨hφ, fun e f => congrFun (congrFun hE e) f⟩, fun ψ hψ => huniq ψ hψ.1⟩

/-- The classical automorphism group of the complete hypergraph on `V` is `S_V`,
acting on the vertices. -/
theorem complete_aut_equiv (V : Type u) [DecidableEq V] :
    ∃ Θ : (Hypergraph.complete V).Aut ≃* Equiv.Perm V, ∀ g, Θ g = g.1.1 := by
  refine ⟨{
    toFun := fun g => g.1.1
    invFun := fun σ => ⟨(σ, edgeHom V σ), fun _ => ⟨rfl, rfl⟩⟩
    left_inv := fun g => Subtype.ext (Prod.ext rfl (Equiv.ext fun e =>
      Prod.ext (g.2 e).1 (g.2 e).2))
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl }, fun _ => rfl⟩

end Faross
