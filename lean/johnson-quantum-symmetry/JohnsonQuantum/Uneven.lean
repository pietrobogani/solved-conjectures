import JohnsonQuantum.Block

namespace JohnsonQuantum

open Finset

variable {B : Type*} [CStarAlgebra B] {n r : ℕ} {w : Matrix (Fin n) (Fin n) B}

private lemma mul_eq_zero_of_anticomm {a b : B} (ha : a * a = a) (hb : b * b = b)
    (h : a * b + b * a = 0) : a * b = 0 ∧ b * a = 0 := by
  have h1 : a * b + a * b * a = 0 := by
    have := congrArg (a * ·) h
    simpa only [mul_add, ← mul_assoc, ha, mul_zero] using this
  have h2 : a * b * a + b * a = 0 := by
    have := congrArg (· * a) h
    simpa only [add_mul, mul_assoc b a a, ha, zero_mul] using this
  have hab : a * b = b * a :=
    add_right_cancel (b := a * b * a) (h1.trans (by rw [add_comm, h2]))
  rw [← hab, ← two_smul ℝ] at h
  have h0 := (smul_eq_zero.1 h).resolve_left (two_ne_zero)
  exact ⟨h0, hab ▸ h0⟩

/-- In the uneven case the entries in one column multiply to zero. -/
private lemma col_mul (h : Block ((r : ℝ) - 1) w) (hr : 2 ≤ r) (hrn : r < n) (hn : n ≠ 2 * r)
    {i k : Fin n} (hik : i ≠ k) (j : Fin n) : w i j * w k j = 0 := by
  have idem : ∀ i, w i j * w i j = w i j := by
    intro i
    have hsum := sum_congr (s₁ := univ.erase i) rfl fun k hk =>
      h.col_line i k j (ne_of_mem_erase hk).symm
    simp only [sum_add_distrib, ← smul_sum, ← mul_sum, ← sum_mul, sum_const,
      card_univ, Fintype.card_fin, sum_erase_eq_sub (mem_univ i),
      h.col_sum, h.sum_sq_col hr hrn, ← Nat.cast_smul_eq_nsmul ℝ] at hsum
    rw [← sub_eq_zero] at hsum
    have : (2 * (r : ℝ) - n) • (w i j - w i j * w i j) = 0 := by
      rw [← hsum]
      simp only [mul_one, one_mul, mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℝ]
      module
    have hne : 2 * (r : ℝ) - n ≠ 0 := by
      intro e
      rw [sub_eq_zero] at e
      exact hn (by exact_mod_cast e.symm)
    exact (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hne)).symm
  have hl := h.col_line i k j hik
  rw [idem i, idem k, add_assoc, add_eq_right] at hl
  have hm : (r : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  exact (mul_eq_zero_of_anticomm (idem i) (idem k) ((smul_eq_zero.1 hl).resolve_left hm)).1

/-- **Part D.** For `n ≠ 2 r` all entries of the compression commute. -/
theorem Block.commute_of_ne (h : Block ((r : ℝ) - 1) w) (hr : 2 ≤ r) (hrn : r < n)
    (hn : n ≠ 2 * r) : ∀ i j k l, Commute (w i j) (w k l) := by
  have col : ∀ i k j, ⁅w i j, w k j⁆ = 0 := by
    intro i k j
    rcases eq_or_ne i k with rfl | hik
    · simp [Ring.lie_def]
    · rw [Ring.lie_def, col_mul h hr hrn hn hik, col_mul h hr hrn hn hik.symm, sub_self]
  have row : ∀ i j l, ⁅w i j, w i l⁆ = 0 := fun i j l => by
    rcases eq_or_ne j l with rfl | hjl
    · simp [Ring.lie_def]
    · have h1 := col_mul h.transpose hr hrn hn hjl i
      have h2 := col_mul h.transpose hr hrn hn hjl.symm i
      simp only [Matrix.transpose_apply] at h1 h2
      rw [Ring.lie_def, h1, h2, sub_self]
  intro i j k l
  rw [commute_iff_lie_eq]
  rcases eq_or_ne i k with rfl | hik
  · exact row i j l
  rcases eq_or_ne j l with rfl | hjl
  · exact col i k j
  have hm : (r : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have c := h.col_rect i k j l hik hjl
  have d := h.row_rect i k j l hik hjl
  rw [row, row, add_zero, add_zero] at c
  rw [col, col, add_zero, add_zero] at d
  replace c := (smul_eq_zero.1 c).resolve_left hm
  replace d := (smul_eq_zero.1 d).resolve_left hm
  have e : (2 : ℝ) • ⁅w i j, w k l⁆ = 0 := by
    have hsum := congrArg₂ (· + ·) c d
    simp only [add_zero] at hsum
    rw [← hsum]
    simp only [Ring.lie_def]
    module
  exact (smul_eq_zero.1 e).resolve_left two_ne_zero

end JohnsonQuantum
