import JohnsonQuantum.Compress
import JohnsonQuantum.Quad
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.NoncommRing

namespace JohnsonQuantum

open Finset Matrix

variable {B : Type*} [CStarAlgebra B] {n r : ℕ}

/-- The quadratic relations satisfied by the compression. -/
structure Block {n : ℕ} (m : ℝ) (w : Matrix (Fin n) (Fin n) B) : Prop where
  sa : ∀ i j, IsSelfAdjoint (w i j)
  row_sum : ∀ i, ∑ j, w i j = 1
  col_sum : ∀ j, ∑ i, w i j = 1
  col_line : ∀ i k j, i ≠ k →
    m • (w i j * w k j + w k j * w i j) + w i j * w i j + w k j * w k j = w i j + w k j
  row_line : ∀ i j l, j ≠ l →
    m • (w i j * w i l + w i l * w i j) + w i j * w i j + w i l * w i l = w i j + w i l
  col_rect : ∀ i k j l, i ≠ k → j ≠ l →
    m • (⁅w i j, w k l⁆ + ⁅w k j, w i l⁆) + ⁅w i j, w i l⁆ + ⁅w k j, w k l⁆ = 0
  row_rect : ∀ i k j l, i ≠ k → j ≠ l →
    m • (⁅w i j, w k l⁆ + ⁅w i l, w k j⁆) + ⁅w i j, w k j⁆ + ⁅w i l, w k l⁆ = 0

theorem Block.transpose {m : ℝ} {w : Matrix (Fin n) (Fin n) B} (h : Block m w) : Block m wᵀ where
  sa i j := h.sa j i
  row_sum := h.col_sum
  col_sum := h.row_sum
  col_line i k j hik := h.row_line j i k hik
  row_line i j l hjl := h.col_line j l i hjl
  col_rect i k j l hik hjl := h.row_rect j l i k hjl hik
  row_rect i k j l hik hjl := h.col_rect j l i k hjl hik

/-- In one row of a magic unitary, sums of entries multiply by intersecting the index sets. -/
private lemma sum_row_mul_sum_row {V : Type*} [Fintype V] [DecidableEq V] {u : Matrix V V B}
    (hu : IsMagicUnitary u) (y : V) (s t : Finset V) :
    (∑ x ∈ s, u y x) * (∑ x ∈ t, u y x) = ∑ x ∈ s ∩ t, u y x := by
  rw [sum_mul_sum, ← sum_ite_mem]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · rw [sum_eq_single x (fun x' _ h => hu.row_orth y h.symm) (fun h => absurd hx h)]
    exact (hu.proj y x).isIdempotentElem.eq
  · exact sum_eq_zero fun x' hx' => hu.row_orth y fun e => hx (e ▸ hx')

/-- The column relations of `Block`. -/
private lemma col_relations {u : Matrix (KSet n r) (KSet n r) B} {w : Matrix (Fin n) (Fin n) B}
    (hr : 2 ≤ r) (hrn : r + 2 ≤ n) (hu : IsMagicUnitary u) (h : IsCompression u w) :
    (∀ i k j, i ≠ k → ((r : ℝ) - 1) • (w i j * w k j + w k j * w i j) + w i j * w i j
        + w k j * w k j = w i j + w k j) ∧
    (∀ i k j l, i ≠ k →
      ((r : ℝ) - 1) • (⁅w i j, w k l⁆ + ⁅w k j, w i l⁆) + ⁅w i j, w i l⁆ + ⁅w k j, w k l⁆ = 0) := by
  have idem : ∀ (y : KSet n r) j,
      (∑ i ∈ y.1, w i j) * (∑ i ∈ y.1, w i j) = ∑ i ∈ y.1, w i j := fun y j => by
    rw [← h.left, sum_row_mul_sum_row hu, inter_self]
  have comm : ∀ (y : KSet n r) j l,
      (∑ i ∈ y.1, w i j) * (∑ i ∈ y.1, w i l) = (∑ i ∈ y.1, w i l) * ∑ i ∈ y.1, w i j :=
    fun y j l => by
      rw [← h.left, ← h.left, sum_row_mul_sum_row hu, sum_row_mul_sum_row hu, inter_comm]
  constructor
  · intro i k j hik
    have key := quad_rel hr hrn
      (fun i k => w i j * w k j - if i = k then w i j else 0) (fun y hy => ?_) hik
    · simp only [if_neg hik, if_neg hik.symm, if_true, sub_zero] at key
      rw [← sub_eq_zero, ← key]
      abel
    · simp only [sum_sub_distrib, sum_ite_eq, sum_ite_mem, inter_self, ← sum_mul_sum]
      rw [idem ⟨y, hy⟩ j, sub_self]
  · intro i k j l hik
    exact quad_rel hr hrn (fun i k => ⁅w i j, w k l⁆) (fun y hy => by
      simp only [Ring.lie_def, sum_sub_distrib]
      rw [← sum_mul_sum, sum_comm (f := fun i k => w k l * w i j), ← sum_mul_sum,
        comm ⟨y, hy⟩ j l, sub_self]) hik

/-- **C3.** -/
theorem IsCompression.block {u : Matrix (KSet n r) (KSet n r) B} {w : Matrix (Fin n) (Fin n) B}
    (hr : 2 ≤ r) (hrn : r + 2 ≤ n) (hu : IsMagicUnitary u) (h : IsCompression u w) :
    Block ((r : ℝ) - 1) w := by
  have c := col_relations hr hrn hu h
  have t := col_relations hr hrn hu.transpose h.transpose
  exact {
    sa := h.sa
    row_sum := h.row_sum
    col_sum := h.col_sum
    col_line := c.1
    row_line := fun i j l hjl => t.1 j l i hjl
    col_rect := fun i k j l hik _ => c.2 i k j l hik
    row_rect := fun i k j l _ hjl => t.2 j l i k hjl }

/-- **Part D, the constant `e`.** The squares in a column of the compression sum to one. -/
theorem Block.sum_sq_col {w : Matrix (Fin n) (Fin n) B} (h : Block ((r : ℝ) - 1) w)
    (hr : 2 ≤ r) (hrn : r < n) (j : Fin n) : ∑ i, w i j * w i j = 1 := by
  set e := ∑ i, w i j * w i j with he
  have each : ∀ i, (2 * (r : ℝ) - n) • (w i j - w i j * w i j) = 1 - e := by
    intro i
    have hsum := sum_congr (s₁ := univ.erase i) rfl fun k hk =>
      h.col_line i k j (ne_of_mem_erase hk).symm
    simp only [sum_add_distrib, ← smul_sum, ← mul_sum, ← sum_mul, sum_const,
      card_univ, Fintype.card_fin, sum_erase_eq_sub (mem_univ i),
      h.col_sum, ← he, ← Nat.cast_smul_eq_nsmul ℝ] at hsum
    rw [← sub_eq_zero] at hsum
    rw [← sub_eq_zero, ← hsum]
    simp only [mul_one, one_mul, mul_smul_comm]
    module
  have total := sum_congr (s₁ := univ) rfl fun i _ => each i
  rw [← smul_sum, sum_sub_distrib, h.col_sum, ← he, sum_const, card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ] at total
  have : (2 * (r : ℝ) - 2 * n) • (1 - e) = 0 := by
    rw [← sub_eq_zero] at total
    rw [← total]
    module
  have hne : 2 * (r : ℝ) - 2 * n ≠ 0 := by
    have : (r : ℝ) < n := by exact_mod_cast hrn
    linarith
  exact (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hne)).symm

theorem Block.sum_sq_row {w : Matrix (Fin n) (Fin n) B} (h : Block ((r : ℝ) - 1) w)
    (hr : 2 ≤ r) (hrn : r < n) (i : Fin n) : ∑ j, w i j * w i j = 1 :=
  h.transpose.sum_sq_col hr hrn i

end JohnsonQuantum
