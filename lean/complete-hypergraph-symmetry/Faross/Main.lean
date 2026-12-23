import Faross.Exists
import Faross.General
import Faross.Model
import Faross.Proper

/-!
# The theorems

Proofs of the three statements of `Statement.lean`: `Aut⁺` of the complete hypergraph on a finite
set `V` is the symmetric group `S_V` (`answer`); the general form for hypergraphs without
multi-edges containing all edges `({x}, {y})` (`general_answer`); and the existence of
`C(Aut⁺(Γ))` for every finite hypergraph (`universal_exists`).
-/

namespace Faross

universe u w

/-- The quantum automorphism group of the complete hypergraph on a finite set `V` is the classical
symmetric group `S_V`, and it is a proper subgroup of `S_V⁺` exactly when `|V| ≥ 4`. -/
theorem answer : Answer.{u, w} := by
  intro V _ _
  refine ⟨complete_isUniversal V, ?_, Hypergraph.classicalSolutions _ (fun _ _ he => he)
    fun x y => ⟨({x}, {y}), rfl, rfl⟩, complete_aut_equiv V, inclusionInSymmetricPlus V⟩
  -- `S_V` acts faithfully on the disjoint union of vertices and edges
  let ρ : Equiv.Perm V →* Equiv.Perm (V ⊕ (Finset V × Finset V)) :=
    (Equiv.Perm.sumCongrHom _ _).comp ((MonoidHom.id _).prod (edgeHom V))
  have hρ : Function.Injective ρ := Equiv.Perm.sumCongrHom_injective.comp
    fun _ _ h => congrArg Prod.fst h
  have hblock : permMat ρ = Matrix.fromBlocks (symV V) 0 0 (symE V) := by
    ext (i | i) (j | j) σ <;> simp [ρ, permMat, symV, symE, edgeHom]
  exact autPlusIso_of_isUniversal _ (symmetricQG V) rfl ρ hρ _ _ hblock (complete_isUniversal V)

/-- If `Γ` has no multi-edges and contains every edge `({x}, {y})`, then its quantum automorphism
group is its classical automorphism group `Aut(Γ)`. -/
theorem general_answer : GeneralAnswer.{u, w} := by
  intro V E _ _ _ _ Γ hinj hpairs
  exact ⟨isUniversal_aut Γ hinj hpairs,
    autPlusIso_of_isUniversal Γ Γ.autQG rfl Γ.autRep Γ.autRep_injective Γ.autV Γ.autE Γ.autQG_mat
      (isUniversal_aut Γ hinj hpairs),
    Γ.classicalSolutions hinj hpairs⟩

/-- The universal C⋆-algebra `C(Aut⁺(Γ))` of Def. 3.5 exists for every finite hypergraph `Γ`. -/
theorem universal_exists : UniversalExists.{u} := by
  intro V E _ _ _ Γ
  exact exists_isUniversal Γ

end Faross
