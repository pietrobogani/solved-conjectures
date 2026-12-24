import Hmps.Main

/-! Each target statement written out as in `statement/Target.lean`, and the axioms used. -/

open Hmps.Published

universe v

example : w ∈ SynchronousGame.Ic.{v} game ∧ w ∉ game.Ih :=
  Hmps.Published.main.{v}

example : SynchronousGame.Ic.{v} game ≠ game.Ih :=
  Hmps.Published.Ic_ne_Ih.{v}

example : ¬ ∀ (I : Type) [Fintype I] (m : ℕ) [NeZero m] (G : SynchronousGame I m),
    SynchronousGame.Ic.{v} G = G.Ih :=
  Hmps.Published.problem_3_14.{v}

example : w * star w ∈ game.ideal :=
  Hmps.Published.w_mul_star_w_mem

example :
    star (star w) * star w ∈ game.Ih ∧ star w ∉ game.Ih :=
  Hmps.Published.star_w_not_realRadical

example : w ∉ hereditarySubspace game.ideal :=
  Hmps.Published.w_not_mem_hereditarySubspace

example : ∃ n : ℕ, 0 < n ∧
    ∃ π : Alg (Fin 99) 3 →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ, ∀ x ∈ game.ideal, π x = 0 :=
  Hmps.Published.exists_matrix_hom

example : game.Ih ≠ ⊤ ∧ SynchronousGame.Ic.{v} game ≠ ⊤ :=
  Hmps.Published.ideals_proper.{v}

#print axioms Hmps.Published.main
#print axioms Hmps.Published.Ic_ne_Ih
#print axioms Hmps.Published.problem_3_14
#print axioms Hmps.Published.w_mul_star_w_mem
#print axioms Hmps.Published.star_w_not_realRadical
#print axioms Hmps.Published.w_not_mem_hereditarySubspace
#print axioms Hmps.Published.exists_matrix_hom
#print axioms Hmps.Published.ideals_proper
