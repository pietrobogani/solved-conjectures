import JohnsonQuantum.Uneven
import JohnsonQuantum.Even

namespace JohnsonQuantum

open Finset

variable {B : Type*} [CStarAlgebra B] {n r : ℕ}

/-- **F, one element.** Whatever commutes with every `q_j(y) = ∑_{x ∋ j} u y x` commutes with
every entry of `u`. -/
theorem commute_of_commute_sum {u : Matrix (KSet n r) (KSet n r) B} (hu : IsMagicUnitary u)
    {z : B} (hz : ∀ y j, Commute z (∑ x with j ∈ x.1, u y x)) (y x : KSet n r) :
    Commute z (u y x) := by
  have hq : ∀ (j : Fin n) (x : KSet n r),
      (∑ x' with j ∈ x'.1, u y x') * u y x = (if j ∈ x.1 then u y x else 0) ∧
      u y x * (∑ x' with j ∈ x'.1, u y x') = (if j ∈ x.1 then u y x else 0) := by
    intro j x
    have hmem : x ∈ univ.filter (fun x' : KSet n r => j ∈ x'.1) ↔ j ∈ x.1 := by simp
    constructor
    · rw [sum_mul]
      split_ifs with h
      · rw [sum_eq_single_of_mem x (hmem.2 h) fun x' _ hx' => hu.row_orth y hx']
        exact (hu.proj y x).isIdempotentElem.eq
      · exact sum_eq_zero fun x' hx' => hu.row_orth y fun e => h (hmem.1 (e ▸ hx'))
    · rw [mul_sum]
      split_ifs with h
      · rw [sum_eq_single_of_mem x (hmem.2 h) fun x' _ hx' => hu.row_orth y hx'.symm]
        exact (hu.proj y x).isIdempotentElem.eq
      · exact sum_eq_zero fun x' hx' => hu.row_orth y fun e => h (hmem.1 (e.symm ▸ hx'))
  have hzero : ∀ x x' : KSet n r, x ≠ x' → u y x * z * u y x' = 0 := by
    intro x x' hne
    obtain ⟨j, hj, hj'⟩ : ∃ j ∈ x.1, j ∉ x'.1 := by
      by_contra h
      push Not at h
      exact hne (Subtype.ext (eq_of_subset_of_card_le h (by rw [x.2, x'.2])))
    calc u y x * z * u y x'
        = u y x * (∑ a with j ∈ a.1, u y a) * z * u y x' := by rw [(hq j x).2, if_pos hj]
      _ = u y x * (z * ((∑ a with j ∈ a.1, u y a) * u y x')) := by
          rw [mul_assoc (u y x), ← (hz y j).eq]; simp only [mul_assoc]
      _ = 0 := by rw [(hq j x').1, if_neg hj', mul_zero, mul_zero]
  have hL : u y x * z = u y x * z * u y x := by
    conv_lhs => rw [← mul_one (u y x * z), ← hu.row_sum y, mul_sum]
    exact sum_eq_single x (fun x' _ h => hzero x x' h.symm) (by simp)
  have hR : z * u y x = u y x * z * u y x := by
    conv_lhs => rw [← one_mul (z * u y x), ← hu.row_sum y, sum_mul]
    simp only [← mul_assoc]
    exact sum_eq_single x (fun x' _ h => hzero x' x h) (by simp)
  exact hR.trans hL.symm

/-- **F.** If `q_j(y) = ∑_{i ∈ y} w i j` and the entries of `w` commute, then the entries of `u`
commute. The first hypothesis is `IsCompression.left`. -/
theorem commute_of_compression {u : Matrix (KSet n r) (KSet n r) B} (hu : IsMagicUnitary u)
    {w : Matrix (Fin n) (Fin n) B}
    (left : ∀ (y : KSet n r) j, ∑ x with j ∈ x.1, u y x = ∑ i ∈ y.1, w i j)
    (hw : ∀ i j k l, Commute (w i j) (w k l)) (a b c d : KSet n r) :
    Commute (u a b) (u c d) := by
  have hqq : ∀ (y y' : KSet n r) j l,
      Commute (∑ x with j ∈ x.1, u y x) (∑ x with l ∈ x.1, u y' x) := by
    intro y y' j l
    rw [left, left]
    exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun k _ => hw _ _ _ _
  have huq : ∀ (y' : KSet n r) l, Commute (u c d) (∑ x with l ∈ x.1, u y' x) := fun y' l =>
    (commute_of_commute_sum hu (fun y j => hqq y' y l j) c d).symm
  exact (commute_of_commute_sum hu (z := u c d) huq a b).symm

/-- **Core theorem.** For `2 ≤ r ≤ n - 2` and `5 ≤ n`, a magic unitary indexed by the `r`-subsets
that respects intersection sizes has commuting entries. -/
theorem commute_of_loc_inter (hr : 2 ≤ r) (hrn : r + 2 ≤ n) (hn : 5 ≤ n)
    {u : Matrix (KSet n r) (KSet n r) B} (hu : IsMagicUnitary u)
    (hl : Loc u fun x z => (x.1 ∩ z.1).card) : ∀ x y z t, Commute (u x y) (u z t) := by
  obtain ⟨w, hw⟩ := exists_compression (by omega) (by omega) hu hl
  have hb := hw.block hr hrn hu
  refine commute_of_compression hu hw.left ?_
  by_cases h : n = 2 * r
  · exact hb.commute_of_eq (by omega) h
  · exact hb.commute_of_ne hr (by omega) h

end JohnsonQuantum
