import JohnsonQuantum.Statement

namespace JohnsonQuantum

/-- `u` respects `f`: products vanish unless `f` agrees on the row pair and the column pair. -/
def Loc {V α B : Type*} [Mul B] [Zero B] (u : Matrix V V B) (f : V → V → α) : Prop :=
  ∀ x y z w, f x z ≠ f y w → u x y * u z w = 0

/-- The `k`-subsets of `Fin n`. -/
abbrev KSet (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

end JohnsonQuantum
