import Faross.Defs
import Faross.Magic

set_option autoImplicit false

/-! Magic unitaries of size at most three have commuting entries. -/

namespace Faross

open scoped BigOperators

theorem IsMagicUnitary.commute_of_card_le_three {V A : Type*} [Fintype V] [CStarAlgebra A]
    {q : Matrix V V A} (hV : Fintype.card V ≤ 3) (hq : IsMagicUnitary q) (i j k l : V) :
    Commute (q i j) (q k l) := by
  classical
  have hproj (a b : V) : IsStarProjection (q a b) :=
    ⟨hq.idem a b, hq.selfAdjoint a b⟩
  have hrow (a b c : V) (hbc : b ≠ c) : q a b * q a c = 0 :=
    Faross.mul_eq_zero_of_sum_eq_one (p := fun x => q a x)
      (fun x => hproj a x) (hq.row_sum a) hbc
  have hcol (b a c : V) (hac : a ≠ c) : q a b * q c b = 0 :=
    Faross.mul_eq_zero_of_sum_eq_one (p := fun x => q x b)
      (fun x => hproj x b) (hq.col_sum b) hac
  by_cases hik : i = k
  · subst k
    by_cases hjl : j = l
    · subst l
      rfl
    · change q i j * q i l = q i l * q i j
      rw [hrow i j l hjl, hrow i l j (Ne.symm hjl)]
  by_cases hjl : j = l
  · subst l
    change q i j * q k j = q k j * q i j
    rw [hcol j i k hik, hcol j k i (Ne.symm hik)]
  have hvanish (m : V) (hmj : m ≠ j) : q i j * q k l * q i m = 0 := by
    by_cases hml : m = l
    · subst m
      rw [mul_assoc, hcol l k i (Ne.symm hik), mul_zero]
    have hlnot : l ∉ ({m} : Finset V) := by
      simp [(Ne.symm hml)]
    have hjnot : j ∉ insert l ({m} : Finset V) := by
      simp [hjl, (Ne.symm hmj)]
    have hc : (insert j (insert l ({m} : Finset V))).card = 3 := by
      rw [Finset.card_insert_of_notMem hjnot, Finset.card_insert_of_notMem hlnot,
        Finset.card_singleton]
    have hset : (Finset.univ : Finset V) = insert j (insert l {m}) := by
      ext t
      constructor
      · intro _
        by_contra ht
        have htcard : (insert t (insert j (insert l ({m} : Finset V)))).card = 4 := by
          rw [Finset.card_insert_of_notMem ht, hc]
        have hle : (insert t (insert j (insert l ({m} : Finset V)))).card ≤
            Fintype.card V := by
          simpa only [Finset.card_univ] using
            (Finset.card_le_card
              (Finset.subset_univ (insert t (insert j (insert l ({m} : Finset V))))))
        omega
      · intro _
        exact Finset.mem_univ t
    have hs : q k j + (q k l + q k m) = 1 := by
      have hs' := hq.row_sum k
      rw [hset, Finset.sum_insert hjnot, Finset.sum_insert hlnot,
        Finset.sum_singleton] at hs'
      exact hs'
    have hsplit : q k l = 1 - q k j - q k m := by
      apply (eq_sub_iff_add_eq).2
      apply (eq_sub_iff_add_eq).2
      exact (add_comm (q k l + q k m) (q k j)).trans hs
    have hz₁ : q i j * 1 * q i m = 0 := by
      rw [mul_one, hrow i j m (Ne.symm hmj)]
    have hz₂ : q i j * q k j * q i m = 0 := by
      rw [hcol j i k hik, zero_mul]
    have hz₃ : q i j * q k m * q i m = 0 := by
      rw [mul_assoc, hcol m k i (Ne.symm hik), mul_zero]
    rw [hsplit]
    simp only [mul_sub, sub_mul, hz₁, hz₂, hz₃, sub_zero]
  have hprod : q i j * q k l = q i j * q k l * q i j := by
    calc
      q i j * q k l = (q i j * q k l) * (∑ m, q i m) := by
        rw [hq.row_sum i, mul_one]
      _ = ∑ m, (q i j * q k l) * q i m := by
        rw [Finset.mul_sum]
      _ = q i j * q k l * q i j := by
        refine Finset.sum_eq_single j ?_ ?_
        · intro m _ hmj
          exact hvanish m hmj
        · intro hj
          exact (hj (Finset.mem_univ j)).elim
  exact Faross.commute_of_mul_mul_eq (hq.selfAdjoint i j) (hq.selfAdjoint k l) hprod.symm

end Faross
