import JohnsonQuantum.Magic

namespace JohnsonQuantum

open Finset

variable {B : Type*} [CStarAlgebra B] {n k : ℕ}

private lemma card_sdiff_le_one (s z : KSet n k) :
    (s.1 \ z.1).card ≤ 1 ↔ s = z ∨ (s.1 ∩ z.1).card + 1 = k := by
  have h := card_sdiff_add_card_inter s.1 z.1
  rw [s.2] at h
  have h0 : s = z ↔ (s.1 \ z.1).card = 0 := by
    rw [card_eq_zero, sdiff_eq_empty_iff_subset, Subtype.ext_iff]
    exact ⟨fun e => e ▸ Subset.rfl, fun hs => eq_of_subset_of_card_le hs (by rw [s.2, z.2])⟩
  rw [h0]; omega

private lemma card_sdiff_triangle (y t w : Finset (Fin n)) :
    (y \ w).card ≤ (y \ t).card + (t \ w).card := by
  refine le_trans (card_le_card fun a ha => ?_) (card_union_le _ _)
  simp only [mem_sdiff, mem_union] at ha ⊢
  tauto

private lemma exists_between {m : ℕ} (x z : KSet n k) (h : (x.1 \ z.1).card ≤ m + 1) :
    ∃ s : KSet n k, (x.1 \ s.1).card ≤ m ∧ (s.1 \ z.1).card ≤ 1 := by
  by_cases hm : (x.1 \ z.1).card ≤ m
  · exact ⟨z, hm, by simp⟩
  have hc : (x.1 \ z.1).card = (z.1 \ x.1).card := card_sdiff_comm (by rw [x.2, z.2])
  obtain ⟨a, ha⟩ : (x.1 \ z.1).Nonempty := card_pos.1 (by omega)
  obtain ⟨b, hb⟩ : (z.1 \ x.1).Nonempty := card_pos.1 (by omega)
  rw [mem_sdiff] at ha hb
  have hab : a ∉ z.1.erase b := fun h => ha.2 (mem_of_mem_erase h)
  refine ⟨⟨insert a (z.1.erase b), ?_⟩, ?_, ?_⟩
  · rw [card_insert_of_notMem hab, card_erase_add_one hb.1, z.2]
  · have : x.1 \ insert a (z.1.erase b) ⊆ (x.1 \ z.1).erase a := by
      intro c hc
      simp only [mem_sdiff, mem_insert, mem_erase, not_or, not_and] at hc ⊢
      exact ⟨hc.2.1, hc.1, fun hcz => hc.2.2 (fun e => hb.2 (e ▸ hc.1)) hcz⟩
    refine (card_le_card this).trans ?_
    rw [card_erase_of_mem (mem_sdiff.2 ha)]; omega
  · refine (card_le_card (t := {a}) fun c hc => ?_).trans (card_singleton a).le
    simp only [mem_sdiff, mem_insert, mem_erase] at hc
    rw [mem_singleton]
    rcases hc.1 with h | h
    · exact h
    · exact absurd h.2 hc.2

private lemma mul_eq_zero_of_sdiff {u : Matrix (KSet n k) (KSet n k) B} (hu : IsMagicUnitary u)
    (h : Loc u (fun x z : KSet n k => x = z ∨ (x.1 ∩ z.1).card + 1 = k)) :
    ∀ (m : ℕ) (x y z w : KSet n k), (x.1 \ z.1).card ≤ m → ¬ (y.1 \ w.1).card ≤ m →
      u x y * u z w = 0 := by
  intro m
  induction m with
  | zero =>
    intro x y z w hx hy
    have hxz : x = z := by
      rw [Nat.le_zero, card_eq_zero, sdiff_eq_empty_iff_subset] at hx
      exact Subtype.ext (eq_of_subset_of_card_le hx (by rw [x.2, z.2]))
    have hyw : y ≠ w := by rintro rfl; simp at hy
    subst hxz
    exact hu.row_orth x hyw
  | succ m ih =>
    intro x y z w hx hy
    obtain ⟨s, hxs, hsz⟩ := exists_between x z hx
    have : u x y * u z w = ∑ t, u x y * u s t * u z w := by
      rw [← sum_mul, ← mul_sum, hu.row_sum, mul_one]
    rw [this]
    refine sum_eq_zero fun t _ => ?_
    by_cases hyt : (y.1 \ t.1).card ≤ m
    · have htw : ¬ (t.1 \ w.1).card ≤ 1 := fun htw =>
        hy ((card_sdiff_triangle y.1 t.1 w.1).trans (by omega))
      have : u s t * u z w = 0 := by
        refine h s t z w fun e => htw ?_
        rw [card_sdiff_le_one] at hsz ⊢
        exact e.mp hsz
      rw [mul_assoc, this, mul_zero]
    · rw [ih x y s t hxs hyt, zero_mul]

/-- **A3.** A magic unitary respecting the Johnson graph respects all intersection sizes. -/
theorem loc_inter {u : Matrix {s : Finset (Fin n) // s.card = k} {s : Finset (Fin n) // s.card = k} B}
    (hu : IsMagicUnitary u)
    (h : Loc u (fun x z : {s : Finset (Fin n) // s.card = k} =>
      x = z ∨ (x.1 ∩ z.1).card + 1 = k)) :
    Loc u (fun x z => (x.1 ∩ z.1).card) := by
  intro x y z w hne
  have h1 := card_sdiff_add_card_inter x.1 z.1
  have h2 := card_sdiff_add_card_inter y.1 w.1
  rw [x.2] at h1
  rw [y.2] at h2
  rcases lt_or_gt_of_ne (show (x.1 \ z.1).card ≠ (y.1 \ w.1).card by
    intro e; exact hne (show (x.1 ∩ z.1).card = (y.1 ∩ w.1).card by omega)) with hlt | hlt
  · exact mul_eq_zero_of_sdiff hu h _ x y z w le_rfl (by omega)
  · exact mul_eq_zero_of_sdiff hu.transpose h.transpose _ y x w z le_rfl (by omega)

/-- **A4.** A respected real kernel intertwines with the magic unitary. -/
theorem Loc.sum_eq {V : Type*} [Fintype V] {u : Matrix V V B} {f : V → V → ℝ}
    (h : Loc u f) (hu : IsMagicUnitary u) (y x' : V) :
    ∑ x, f x x' • u y x = ∑ y', f y y' • u y' x' := by
  calc ∑ x, f x x' • u y x
      = ∑ x, ∑ y', f x x' • (u y x * u y' x') := by
        refine sum_congr rfl fun x _ => ?_
        rw [← smul_sum, ← mul_sum, hu.col_sum, mul_one]
    _ = ∑ x, ∑ y', f y y' • (u y x * u y' x') := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun y' _ => ?_
        by_cases e : f y y' = f x x'
        · rw [e]
        · rw [h y x y' x' e, smul_zero, smul_zero]
    _ = ∑ y', f y y' • u y' x' := by
        rw [sum_comm]
        refine sum_congr rfl fun y' _ => ?_
        rw [← smul_sum, ← sum_mul, hu.row_sum, one_mul]

end JohnsonQuantum
