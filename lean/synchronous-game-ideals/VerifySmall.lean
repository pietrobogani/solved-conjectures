import Hmps.Main
import Hmps.Small.Main

/-! Each theorem of the eight-question game written out as a statement, and the axioms used by both
examples. -/

open Hmps.Published (Alg SynchronousGame hereditarySubspace)
open Hmps.Small (game w word)

universe v

example : w ∈ SynchronousGame.Ic.{v} game ∧ w ∉ game.Ih :=
  Hmps.Small.main.{v}

example : SynchronousGame.Ic.{v} game ≠ game.Ih :=
  Hmps.Small.Ic_ne_Ih.{v}

example : ¬ ∀ (I : Type) [Fintype I] (m : ℕ) [NeZero m] (G : SynchronousGame I m),
    SynchronousGame.Ic.{v} G = G.Ih :=
  Hmps.Small.problem_3_14.{v}

example : w * star w ∈ game.ideal :=
  Hmps.Small.w_mul_star_w_mem

example :
    star (star w) * star w ∈ game.Ih ∧ star w ∉ game.Ih :=
  Hmps.Small.star_w_not_realRadical

example : w ∉ hereditarySubspace game.ideal :=
  Hmps.Small.w_not_mem_hereditarySubspace

example : ∃ n : ℕ, 0 < n ∧
    ∃ π : Alg (Fin 8) 8 →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ, ∀ x ∈ game.ideal, π x = 0 :=
  Hmps.Small.exists_matrix_hom

example : game.Ih ≠ ⊤ ∧ SynchronousGame.Ic.{v} game ≠ ⊤ :=
  Hmps.Small.ideals_proper.{v}

example : word ∈ SynchronousGame.Ic.{v} game ∧ word ∉ game.Ih :=
  Hmps.Small.word_main.{v}

#print axioms Hmps.Small.main
#print axioms Hmps.Small.Ic_ne_Ih
#print axioms Hmps.Small.problem_3_14
#print axioms Hmps.Small.w_mul_star_w_mem
#print axioms Hmps.Small.star_w_not_realRadical
#print axioms Hmps.Small.w_not_mem_hereditarySubspace
#print axioms Hmps.Small.exists_matrix_hom
#print axioms Hmps.Small.ideals_proper
#print axioms Hmps.Small.word_main
#print axioms Hmps.Published.main
#print axioms Hmps.Published.Ic_ne_Ih
#print axioms Hmps.Published.problem_3_14
#print axioms Hmps.Published.w_mul_star_w_mem
#print axioms Hmps.Published.star_w_not_realRadical
#print axioms Hmps.Published.w_not_mem_hereditarySubspace
#print axioms Hmps.Published.exists_matrix_hom
#print axioms Hmps.Published.ideals_proper
