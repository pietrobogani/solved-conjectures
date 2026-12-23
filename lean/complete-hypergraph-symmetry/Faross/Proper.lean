import Faross.Complete
import Faross.Exists
import Faross.Four
import Faross.Three

/-!
# The inclusion in `S_V⁺`

`Aut⁺` of the complete hypergraph is a proper quantum subgroup of `S_V⁺`
exactly when `|V| ≥ 4`.
-/

namespace Faross

universe u

/-- `C(S_V⁺)` exists and maps onto `C(Aut⁺)` of the complete hypergraph on `V`, respecting the
generators; this map is injective exactly when `|V| ≤ 3`. -/
theorem inclusionInSymmetricPlus (V : Type u) [Fintype V] [DecidableEq V] :
    InclusionInSymmetricPlus V := by
  have hi := complete_isUniversal.{u, u} V
  have hgen : StarAlgebra.adjoin ℂ {a : Equiv.Perm V → ℂ | ∃ i j, a = symV V i j} = ⊤ :=
    adjoin_permMat_eq_top (MonoidHom.id (Equiv.Perm V)) Function.injective_id
  refine ⟨exists_isUniversalMagic V, ?_⟩
  intro P A _ _ p uV uE hP hA
  obtain ⟨f, hf, _⟩ :=
    hA.2 (Equiv.Perm V → ℂ) (symV V) (symE V) hi.1
  obtain ⟨g, hg, _⟩ := hi.2 A uV uE hA.1
  have hgf : g.comp f = StarAlgHom.id ℂ A := by
    apply (hA.2 A uV uE hA.1).unique
    · constructor
      · intro x y
        change g (f (uV x y)) = uV x y
        rw [hf.1 x y, hg.1 x y]
      · intro e d
        change g (f (uE e d)) = uE e d
        rw [hf.2 e d, hg.2 e d]
    · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hfg : f.comp g = StarAlgHom.id ℂ (Equiv.Perm V → ℂ) := by
    apply (hi.2 (Equiv.Perm V → ℂ) (symV V) (symE V) hi.1).unique
    · constructor
      · intro x y
        change f (g (symV V x y)) = symV V x y
        rw [hg.1 x y, hf.1 x y]
      · intro e d
        change f (g (symE V e d)) = symE V e d
        rw [hg.2 e d, hf.2 e d]
    · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hgf_apply (a : A) : g (f a) = a :=
    congrArg (fun φ : A →⋆ₐ[ℂ] A => φ a) hgf
  have hfg_apply (b : Equiv.Perm V → ℂ) : f (g b) = b :=
    congrArg (fun φ : (Equiv.Perm V → ℂ) →⋆ₐ[ℂ] (Equiv.Perm V → ℂ) => φ b) hfg
  have hg_inj : Function.Injective g := by
    intro b c h
    calc
      b = f (g b) := (hfg_apply b).symm
      _ = f (g c) := congrArg (fun a => f a) h
      _ = c := hfg_apply c
  obtain ⟨σ, hσ, hσ_unique⟩ :=
    hP.2 (Equiv.Perm V → ℂ) (symV V) hi.1.vertex
  have hσ_surj : Function.Surjective σ := by
    have hr : ⊤ ≤ σ.range := by
      rw [← hgen]
      apply StarAlgebra.adjoin_le
      rintro _ ⟨i, j, rfl⟩
      exact ⟨p i j, hσ i j⟩
    intro b
    have hb : b ∈ σ.range := hr (by simp)
    exact hb
  refine ⟨g.comp σ, ?_, ?_, ?_, ?_⟩
  · intro x y
    change g (σ (p x y)) = uV x y
    rw [hσ x y, hg.1 x y]
  · intro π' hπ'
    have hcomp : f.comp π' = σ := by
      apply hσ_unique
      intro x y
      change f (π' (p x y)) = symV V x y
      rw [hπ' x y, hf.1 x y]
    ext a
    change π' a = g (σ a)
    have ha : f (π' a) = σ a :=
      congrArg (fun φ : P →⋆ₐ[ℂ] (Equiv.Perm V → ℂ) => φ a) hcomp
    rw [← ha, hgf_apply]
  · intro a
    obtain ⟨x, hx⟩ := hσ_surj (f a)
    exact ⟨x, (congrArg (fun b => g b) hx).trans (hgf_apply a)⟩
  · constructor
    · intro hπ_inj
      have hσ_inj : Function.Injective σ := by
        intro x y hxy
        apply hπ_inj
        exact congrArg (fun b => g b) hxy
      by_cases hn : Fintype.card V ≤ 3
      · exact hn
      · have hlarge : 4 ≤ Fintype.card V :=
          Nat.succ_le_of_lt (lt_of_not_ge hn)
        obtain ⟨B, instB, q, hq, i, j, k, l, hnc⟩ := exists_magic_not_commute V hlarge
        let : CStarAlgebra B := instB
        obtain ⟨θ, hθ, _⟩ := hP.2 B q hq
        have hpcomm : p i j * p k l = p k l * p i j := by
          apply hσ_inj
          simpa only [map_mul] using
            (mul_comm (σ (p i j)) (σ (p k l)))
        exfalso
        apply hnc
        change q i j * q k l = q k l * q i j
        simpa only [map_mul, hθ] using congrArg (fun a => θ a) hpcomm
    · intro hn
      obtain ⟨τ, hτ, _⟩ :=
        lift_perm p hP.1 (hP.1.commute_of_card_le_three hn)
      have hτσ : τ.comp σ = StarAlgHom.id ℂ P := by
        apply (hP.2 P p hP.1).unique
        · intro i j
          change τ (σ (p i j)) = p i j
          rw [hσ i j, hτ i j]
        · intro i j
          rfl
      have hτσ_apply (a : P) : τ (σ a) = a :=
        congrArg (fun φ : P →⋆ₐ[ℂ] P => φ a) hτσ
      intro x y hxy
      have hs : σ x = σ y := hg_inj hxy
      calc
        x = τ (σ x) := (hτσ_apply x).symm
        _ = τ (σ y) := congrArg (fun b => τ b) hs
        _ = y := hτσ_apply y

end Faross
