import Hmps.Small.Readout
import Hmps.Small.Model

/-!
HMPS Problem 3.14, eight-question game: `I^c ≠ I^h` for the game of `Hmps.Small.Game`, from the readout and the model.
-/

namespace Hmps.Small

open Hmps.Published
open Var

universe v

/-- The representation of the game by the dimension-8 model over dual numbers. -/
theorem exists_model_hom : ∃ ρ : Alg (Fin 8) 8 →⋆ₐ[ℂ] DualNumber (Matrix (Fin 8) (Fin 8) ℂ),
    (∀ x ∈ game.ideal, ρ x = 0) ∧ ρ w ≠ 0 ∧ ρ word ≠ 0 := by
  obtain ⟨ρ, hρ, h0⟩ := exists_hom_of_strategy game Model.pModel_isStrategy Model.pModel_star
  refine ⟨ρ, h0, ?_, ?_⟩
  · rw [w, map_mul, proj, proj, map_sum, map_sum]
    simp only [hρ]
    exact Model.pModel_w_ne_zero
  · rw [word, map_mul, hρ, hρ]
    exact Model.pModel_word_ne_zero

/-- The adjoint of a product of two self-adjoint elements. Stated for any `*`-ring, because `Alg`
carries two syntactically different multiplication instances. -/
private theorem star_mul_of_selfAdjoint {R : Type*} [Semiring R] [StarRing R] {a b : R}
    (ha : star a = a) (hb : star b = b) : star (a * b) = b * a := by
  rw [star_mul, ha, hb]

private theorem star_proj (q : Fin 8) (X : Var) (t : Bool) : star (proj q X t) = proj q X t := by
  rw [proj, star_sum]
  exact Finset.sum_congr rfl fun a _ => (isStarProjection_e q a).isSelfAdjoint.star_eq

/-- `w w*` lies in the ideal of the game. -/
theorem w_mul_star_w_mem : w * star w ∈ game.ideal := by
  refine mem_ideal_of_forall_strategy game fun R _ π h2 hs => ?_
  have hsw : star w = proj 3 b false * proj 0 P true :=
    star_mul_of_selfAdjoint (star_proj _ _ _) (star_proj _ _ _)
  have hπ (q : Fin 8) (X : Var) (t : Bool) :
      π (proj q X t) = ∑ a with val q a X = some t, π (e q a) := by
    rw [proj, map_sum]
  have hcc : π (proj 3 b false) * π (proj 3 b false) = π (proj 3 b false) := by
    rw [hπ, sum_eq_rowHom hs, ← map_mul]
    refine rowHom_congr hs 3 fun a _ => ?_
    simp
  have h : π (proj 0 P true) * π (proj 3 b false) * π (proj 0 P true) = 0 := by
    simp only [hπ]
    exact readout h2 hs
  rw [hsw, w, map_mul, map_mul, map_mul, mul_assoc, ← mul_assoc (π (proj 3 b false)), hcc,
    ← mul_assoc]
  exact h

theorem w_mem_Ic : w ∈ SynchronousGame.Ic.{v} game :=
  mem_Ic_of_mul_star_self_mem game w_mul_star_w_mem

theorem w_not_mem_Ih : w ∉ game.Ih := by
  obtain ⟨ρ, h0, hw, -⟩ := exists_model_hom
  exact not_mem_Ih_of_dual_hom game ρ h0 hw

/-- **Main theorem**, for the Hilbert spaces of every universe. -/
theorem main : w ∈ SynchronousGame.Ic.{v} game ∧ w ∉ game.Ih :=
  ⟨w_mem_Ic, w_not_mem_Ih⟩

theorem Ic_ne_Ih : SynchronousGame.Ic.{v} game ≠ game.Ih := fun h =>
  main.{v}.2 (h ▸ main.{v}.1)

/-- **Problem 3.14** has a negative answer. -/
theorem problem_3_14 : ¬ ∀ (I : Type) [Fintype I] (m : ℕ) [NeZero m] (G : SynchronousGame I m),
    SynchronousGame.Ic.{v} G = G.Ih := fun h => Ic_ne_Ih.{v} (h (Fin 8) 8 game)

/-- `I^h` is not real radical. With `a = w*`, `a*a ∈ I^h` and `a ∉ I^h`. -/
theorem star_w_not_realRadical :
    star (star w) * star w ∈ game.Ih ∧ star w ∉ game.Ih := by
  refine ⟨by rw [star_star]; exact game.ideal_le_Ih w_mul_star_w_mem, fun h => w_not_mem_Ih ?_⟩
  have h' : star (star w) ∈ game.Ih := (isLeast_hereditaryIdeal game.ideal).1.2.1 _ h
  rwa [star_star] at h'

/-- `w` is outside the smallest hereditary self-adjoint subspace. -/
theorem w_not_mem_hereditarySubspace : w ∉ hereditarySubspace game.ideal := by
  obtain ⟨ρ, h0, hw, -⟩ := exists_model_hom
  exact not_mem_hereditarySubspace_of_dual_hom game ρ h0 hw

/-- A matrix representation of the algebra of the game. -/
theorem exists_matrix_hom : ∃ n : ℕ, 0 < n ∧
    ∃ π : Alg (Fin 8) 8 →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ, ∀ x ∈ game.ideal, π x = 0 := by
  obtain ⟨ρ, h0, -⟩ := exists_model_hom
  exact ⟨8, by norm_num, exists_matrix_hom_of_dual_hom game ρ h0⟩

/-- Both ideals are proper. -/
theorem ideals_proper : game.Ih ≠ ⊤ ∧ SynchronousGame.Ic.{v} game ≠ ⊤ := by
  obtain ⟨ρ, h0, -⟩ := exists_model_hom
  exact ideals_ne_top_of_dual_hom game ρ h0

/-- Already a product of two generators separates the ideals. -/
theorem word_main : word ∈ SynchronousGame.Ic.{v} game ∧ word ∉ game.Ih := by
  refine ⟨?_, ?_⟩
  · have h : word - e 0 0 * w * e 3 1 ∈ SynchronousGame.Ic.{v} game :=
      game.Ih_le_Ic (game.ideal_le_Ih word_sub_mem)
    have h' : e 0 0 * w * e 3 1 ∈ SynchronousGame.Ic.{v} game :=
      (SynchronousGame.Ic.{v} game).mul_mem_right _ _
        ((SynchronousGame.Ic.{v} game).mul_mem_left _ _ w_mem_Ic)
    simpa using (SynchronousGame.Ic.{v} game).add_mem h h'
  · obtain ⟨ρ, h0, -, hw⟩ := exists_model_hom
    exact not_mem_Ih_of_dual_hom game ρ h0 hw

end Hmps.Small
