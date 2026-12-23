import JohnsonQuantum.Magic

namespace JohnsonQuantum

universe w

open Finset

/-- **H1.** A magic unitary on at most three points has commuting entries. -/
theorem commute_of_card_le_three {V B : Type*} [Fintype V] [CStarAlgebra B]
    (hV : Fintype.card V ≤ 3) {u : Matrix V V B} (hu : IsMagicUnitary u) (x y x' y' : V) :
    Commute (u x y) (u x' y') := by
  classical
  by_cases hx : x = x'
  · subst hx
    by_cases hy : y = y'
    · subst hy; exact Commute.refl _
    · exact (hu.row_orth x hy).trans (hu.row_orth x (Ne.symm hy)).symm
  by_cases hy : y = y'
  · subst hy
    exact (hu.col_orth y hx).trans (hu.col_orth y (Ne.symm hx)).symm
  have key : ∀ t, t ≠ y → u x y * u x' y' * u x t = 0 := by
    intro t ht
    by_cases h : t = y'
    · subst h
      rw [mul_assoc, hu.col_orth t (Ne.symm hx), mul_zero]
    have huniv : ({y, y', t} : Finset V) = univ := by
      refine eq_univ_of_card _ (le_antisymm (card_le_univ _) (hV.trans ?_))
      rw [card_insert_of_notMem, card_pair (Ne.symm h)]
      simp [hy, Ne.symm ht]
    have hsum : u x' y + (u x' y' + u x' t) = 1 := by
      rw [← hu.row_sum x', ← huniv, sum_insert (by simp [hy, Ne.symm ht]),
        sum_pair (Ne.symm h)]
    have h1 : u x y * u x' y' = u x y - u x y * u x' t := by
      have h0 : u x y * u x' y = 0 := hu.col_orth y hx
      have := congrArg (u x y * ·) hsum
      simp only [mul_add, h0, zero_add, mul_one] at this
      exact eq_sub_of_add_eq this
    rw [h1, sub_mul, hu.row_orth x (Ne.symm ht), mul_assoc, hu.col_orth t (Ne.symm hx),
      mul_zero, sub_zero]
  have h2 : u x y * u x' y' = u x y * u x' y' * u x y := by
    conv_lhs => rw [← mul_one (u x y * u x' y'), ← hu.row_sum x, mul_sum]
    exact sum_eq_single y (fun t _ ht => key t ht) (by simp)
  have hsa : ∀ a b, star (u a b) = u a b := fun a b => (hu.proj a b).isSelfAdjoint.star_eq
  have h3 := congrArg star h2
  simp only [star_mul, hsa, ← mul_assoc] at h3
  exact h2.trans h3.symm

/-- **H2.** `J(n, k)` with at most three vertices has no quantum symmetry. -/
theorem not_hasQuantumSymmetry_of_small {n k : ℕ} (h : n ≤ 3 ∨ k = 0 ∨ n ≤ k) :
    ¬ HasQuantumSymmetry.{w} (johnson n k) := by
  rintro ⟨B, _, u, hu, _, x, y, z, t, hc⟩
  refine hc (commute_of_card_le_three ?_ hu x y z t)
  rw [Fintype.card_finset_len, Fintype.card_fin]
  rcases h with h | rfl | h
  · rcases lt_or_ge n k with hk | hk
    · simp [Nat.choose_eq_zero_of_lt hk]
    · have : k ≤ 3 := hk.trans h
      interval_cases n <;> interval_cases k <;> decide
  · simp
  · rcases h.lt_or_eq with h | rfl
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp

end JohnsonQuantum
