import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
L9 (chain peeling) of `proof.md`, abstract form (Explorer, 2026-12-12 CET).

`P` = type-2 pairs, `E` = internal edges, `ed p i` = the internal edge at the `i`-th vertex of `p`
(an "end"). Hypotheses: the two ends of a pair lie on different edges (`hne`), and no edge carries
three distinct ends (`hm`, the matching property: an edge has two endpoints, each in at most one pair).
An end of `S` is terminal if no other end of `S` lies on its edge; `T S` counts terminal ends
(= edges with exactly one end in `V(S)`).
Picks: `Q` = pairs whose square good vertex is added (covers both edges of the pair);
`K` = ends whose vertex is added (covers the collision of its pair and of the pair at the other end
of its edge).
-/

namespace IdentifyingCodeEquality.Peeling

open Finset

variable {P E : Type*} [DecidableEq P] [DecidableEq E] (ed : P → Fin 2 → E)

def ends (S : Finset P) : Finset (P × Fin 2) := S ×ˢ (univ : Finset (Fin 2))

omit [DecidableEq P] [DecidableEq E] in
lemma mem_ends {S : Finset P} {x : P × Fin 2} : x ∈ ends S ↔ x.1 ∈ S := by
  simp [ends]

def IsTerm (S : Finset P) (x : P × Fin 2) : Prop :=
  ∀ y ∈ ends S, ed y.1 y.2 = ed x.1 x.2 → y = x

instance (S : Finset P) (x : P × Fin 2) : Decidable (IsTerm ed S x) := by
  unfold IsTerm; infer_instance

def T (S : Finset P) : ℕ := ((ends S).filter (IsTerm ed S)).card

def tc (S : Finset P) (p : P) : ℕ := ((univ : Finset (Fin 2)).filter fun i => IsTerm ed S (p, i)).card

variable {ed}

omit [DecidableEq P] [DecidableEq E] in
lemma isTerm_mono {S S' : Finset P} (h : S' ⊆ S) {x : P × Fin 2} (hx : IsTerm ed S x) :
    IsTerm ed S' x := fun y hy he => hx y (mem_ends.2 (h (mem_ends.1 hy))) he

omit [DecidableEq P] [DecidableEq E] in
lemma same_pair (hne : ∀ p, ed p 0 ≠ ed p 1) {p : P} {i j : Fin 2} (h : ed p i = ed p j) : i = j := by
  fin_cases i <;> fin_cases j <;> simp_all [hne p, (hne p).symm]

/-- Removing one pair: `T (S.erase p) + 2 tc S p ≤ T S + 2`. -/
lemma T_erase (hne : ∀ p, ed p 0 ≠ ed p 1)
    (hm : ∀ x y z : P × Fin 2, ed x.1 x.2 = ed y.1 y.2 → ed x.1 x.2 = ed z.1 z.2 →
      x = y ∨ x = z ∨ y = z)
    {S : Finset P} {p : P} (hp : p ∈ S) :
    T ed (S.erase p) + 2 * tc ed S p ≤ T ed S + 2 := by
  set S' := S.erase p with hS'
  have hsub : S' ⊆ S := erase_subset p S
  set B := (ends S').filter (IsTerm ed S)
  set C := (ends S').filter (fun x => IsTerm ed S' x ∧ ¬ IsTerm ed S x)
  set Fp := (univ : Finset (Fin 2)).filter fun i => IsTerm ed S (p, i)
  set Fn := (univ : Finset (Fin 2)).filter fun i => ¬ IsTerm ed S (p, i)
  -- step 1: T S' ≤ |B| + |C|
  have h1 : T ed S' ≤ B.card + C.card := by
    calc T ed S' ≤ (B ∪ C).card := by
          apply card_le_card
          intro x hx
          simp only [mem_filter] at hx
          by_cases h : IsTerm ed S x
          · exact mem_union_left _ (mem_filter.2 ⟨hx.1, h⟩)
          · exact mem_union_right _ (mem_filter.2 ⟨hx.1, hx.2, h⟩)
      _ ≤ B.card + C.card := card_union_le _ _
  -- step 2: |B| + tc S p ≤ T S
  have h2 : B.card + tc ed S p ≤ T ed S := by
    have hdisj : Disjoint B (Fp.image fun i => (p, i)) := by
      rw [disjoint_left]
      intro x hxB hxI
      simp only [B, mem_filter, mem_ends] at hxB
      obtain ⟨i, -, rfl⟩ := mem_image.1 hxI
      simp [hS'] at hxB
    have himg : (Fp.image fun i => (p, i)).card = tc ed S p := by
      rw [card_image_of_injective _ (fun a b h => by simpa using h)]; rfl
    calc B.card + tc ed S p = (B ∪ Fp.image fun i => (p, i)).card := by
          rw [card_union_of_disjoint hdisj, himg]
      _ ≤ T ed S := by
          apply card_le_card
          intro x hx
          rcases mem_union.1 hx with hx | hx
          · simp only [B, mem_filter] at hx
            exact mem_filter.2 ⟨mem_ends.2 (hsub (mem_ends.1 hx.1)), hx.2⟩
          · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
            exact mem_filter.2 ⟨mem_ends.2 hp, (mem_filter.1 hi).2⟩
  -- step 3: |C| ≤ |Fn|
  have key : ∀ x ∈ C, ∃ j, ed p j = ed x.1 x.2 := by
    intro x hx
    simp only [C, mem_filter, mem_ends] at hx
    obtain ⟨hxS', hT', hT⟩ := hx
    simp only [IsTerm, not_forall] at hT
    obtain ⟨y, hy, he, hne'⟩ := hT
    have hyp : y.1 = p := by
      by_contra hyp
      exact hne' (hT' y (mem_ends.2 (mem_erase.2 ⟨hyp, mem_ends.1 hy⟩)) he)
    exact ⟨y.2, by rw [← hyp]; exact he⟩
  have hxp : ∀ x ∈ C, x.1 ≠ p := by
    intro x hx
    simp only [C, mem_filter, mem_ends, hS'] at hx
    exact (mem_erase.1 hx.1).1
  let f : P × Fin 2 → Fin 2 := fun x => if ed p 0 = ed x.1 x.2 then 0 else 1
  have hf : ∀ x j, ed p j = ed x.1 x.2 → f x = j := by
    intro x j hj
    by_cases h0 : ed p 0 = ed x.1 x.2
    · simp only [f, if_pos h0]; exact (same_pair hne (hj.trans h0.symm)).symm
    · simp only [f, if_neg h0]
      have hj0 : j ≠ 0 := by rintro rfl; exact h0 hj
      revert hj0; fin_cases j <;> simp
  have h3 : C.card ≤ Fn.card := by
    apply card_le_card_of_injOn f
    · intro x hx
      have hx : x ∈ C := Finset.mem_coe.mp hx
      obtain ⟨j, hj⟩ := key x hx
      have hfx := hf x j hj
      apply Finset.mem_coe.mpr
      simp only [Fn, mem_filter, mem_univ, true_and]
      rw [hfx]
      intro hT
      have hxC := hx
      simp only [C, mem_filter] at hx
      have := hT x (mem_ends.2 (hsub (mem_ends.1 hx.1))) hj.symm
      exact hxp x hxC (by rw [this])
    · intro x1 hx1 x2 hx2 h12
      have hx1 : x1 ∈ C := Finset.mem_coe.mp hx1
      have hx2 : x2 ∈ C := Finset.mem_coe.mp hx2
      obtain ⟨j1, hj1⟩ := key x1 hx1
      obtain ⟨j2, hj2⟩ := key x2 hx2
      have e1 := hf x1 j1 hj1
      have e2 := hf x2 j2 hj2
      have hj : j1 = j2 := by rw [← e1, ← e2]; exact h12
      subst hj
      rcases hm (p, j1) x1 x2 hj1 hj2 with h | h | h
      · exact absurd (by rw [← h]) (hxp x1 hx1)
      · exact absurd (by rw [← h]) (hxp x2 hx2)
      · exact h
  have h4 : Fp.card + Fn.card = 2 := by
    rw [card_filter_add_card_filter_not]; simp
  have : tc ed S p = Fp.card := rfl
  omega

lemma tc_le_two (S : Finset P) (p : P) : tc ed S p ≤ 2 :=
  (card_filter_le _ _).trans (by simp)

lemma exists_nonterm {S : Finset P} {p : P} (h : tc ed S p ≠ 2) : ∃ i, ¬ IsTerm ed S (p, i) := by
  by_contra hc
  push Not at hc
  apply h
  unfold tc
  rw [filter_true_of_mem (fun i _ => hc i)]
  simp

omit [DecidableEq P] [DecidableEq E] in
lemma partner (hne : ∀ p, ed p 0 ≠ ed p 1) {S : Finset P} {p : P} {i : Fin 2}
    (h : ¬ IsTerm ed S (p, i)) : ∃ y ∈ ends S, ed y.1 y.2 = ed p i ∧ y.1 ≠ p := by
  simp only [IsTerm, not_forall] at h
  obtain ⟨y, hy, he, hyx⟩ := h
  refine ⟨y, hy, he, fun hyp => hyx (Prod.ext hyp ?_)⟩
  rw [hyp] at he
  exact same_pair hne he

lemma tc_succ
    (hm : ∀ x y z : P × Fin 2, ed x.1 x.2 = ed y.1 y.2 → ed x.1 x.2 = ed z.1 z.2 →
      x = y ∨ x = z ∨ y = z)
    {S : Finset P} {p1 p2 : P} {i j : Fin 2} (hp1 : p1 ∈ S) (hne12 : p2 ≠ p1)
    (he : ed p2 j = ed p1 i) : tc ed S p2 + 1 ≤ tc ed (S.erase p1) p2 := by
  have hsub : ((univ : Finset (Fin 2)).filter fun k => IsTerm ed S (p2, k)) ⊆
      (univ.filter fun k => IsTerm ed (S.erase p1) (p2, k)) := fun k hk =>
    mem_filter.2 ⟨mem_univ _, isTerm_mono (erase_subset _ _) (mem_filter.1 hk).2⟩
  have hjn : j ∉ ((univ : Finset (Fin 2)).filter fun k => IsTerm ed S (p2, k)) := by
    intro hj
    have := (mem_filter.1 hj).2 (p1, i) (mem_ends.2 hp1) he.symm
    exact hne12 (congrArg Prod.fst this).symm
  have hj1 : j ∈ ((univ : Finset (Fin 2)).filter fun k => IsTerm ed (S.erase p1) (p2, k)) := by
    refine mem_filter.2 ⟨mem_univ _, fun z hz hze => ?_⟩
    rcases hm (p2, j) z (p1, i) hze.symm he with h | h | h
    · exact h.symm
    · exact absurd (congrArg Prod.fst h) hne12
    · exact absurd (congrArg Prod.fst h) (mem_erase.1 (mem_ends.1 hz)).1
  have hss := (ssubset_iff_of_subset hsub).2 ⟨j, hj1, hjn⟩
  exact card_lt_card hss

/-- **L9, abstract form.** -/
theorem peel (hne : ∀ p, ed p 0 ≠ ed p 1)
    (hm : ∀ x y z : P × Fin 2, ed x.1 x.2 = ed y.1 y.2 → ed x.1 x.2 = ed z.1 z.2 →
      x = y ∨ x = z ∨ y = z)
    (S : Finset P) : ∃ Q : Finset P, ∃ K : Finset (P × Fin 2),
      (∀ x ∈ ends S, ∃ q ∈ Q, ∃ j, ed q j = ed x.1 x.2) ∧
      (∀ p ∈ S, ∃ k ∈ K, k.1 = p ∨ ∃ i, ed p i = ed k.1 k.2) ∧
      3 * (Q.card + K.card) ≤ 4 * S.card + T ed S := by
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
  · exact ⟨∅, ∅, by simp [ends], by simp, by simp⟩
  by_cases hA : ∃ p ∈ S, tc ed S p = 2
  · obtain ⟨p, hp, ht⟩ := hA
    obtain ⟨Q, K, hQ, hK, hc⟩ := ih (S.erase p) (erase_ssubset hp)
    have hT := T_erase hne hm hp
    have hcard := card_erase_of_mem hp
    have hpos : 1 ≤ S.card := card_pos.2 ⟨p, hp⟩
    refine ⟨insert p Q, insert (p, 0) K, ?_, ?_, ?_⟩
    · intro x hx
      by_cases hxp : x.1 = p
      · exact ⟨p, mem_insert_self _ _, x.2, by rw [hxp]⟩
      · obtain ⟨q, hq, j, hj⟩ := hQ x (mem_ends.2 (mem_erase.2 ⟨hxp, mem_ends.1 hx⟩))
        exact ⟨q, mem_insert_of_mem hq, j, hj⟩
    · intro p' hp'
      by_cases h : p' = p
      · exact ⟨(p, 0), mem_insert_self _ _, Or.inl h.symm⟩
      · obtain ⟨k, hk, hk'⟩ := hK p' (mem_erase.2 ⟨h, hp'⟩)
        exact ⟨k, mem_insert_of_mem hk, hk'⟩
    · have := card_insert_le p Q
      have := card_insert_le (p, 0) K
      omega
  · push Not at hA
    obtain ⟨p1, hp1, ht1⟩ : ∃ p1 ∈ S, (∀ p ∈ S, tc ed S p = 0) ∨ tc ed S p1 = 1 := by
      by_cases h1 : ∃ p ∈ S, tc ed S p = 1
      · obtain ⟨p, hp, h⟩ := h1
        exact ⟨p, hp, Or.inr h⟩
      · push Not at h1
        refine ⟨p0, hp0, Or.inl fun p hp => ?_⟩
        have := tc_le_two (ed := ed) S p
        have := hA p hp
        have := h1 p hp
        omega
    obtain ⟨i, hi⟩ := exists_nonterm (hA p1 hp1)
    obtain ⟨⟨p2, j⟩, hy, hye, hyp⟩ := partner hne hi
    have hye' : ed p2 j = ed p1 i := hye
    have hyp' : p2 ≠ p1 := hyp
    have hp2 : p2 ∈ S := mem_ends.1 hy
    have hp2S1 : p2 ∈ S.erase p1 := mem_erase.2 ⟨hyp', hp2⟩
    have hss : (S.erase p1).erase p2 ⊂ S := (erase_ssubset hp2S1).trans (erase_ssubset hp1)
    obtain ⟨Q, K, hQ, hK, hc⟩ := ih _ hss
    have hT1 := T_erase hne hm hp1
    have hT2 := T_erase hne hm hp2S1
    have htc := tc_succ hm hp1 hyp' hye'
    have hc1 := card_erase_of_mem hp1
    have hc2 := card_erase_of_mem hp2S1
    have hpos : 1 ≤ (S.erase p1).card := card_pos.2 ⟨p2, hp2S1⟩
    refine ⟨insert p1 (if tc ed S p2 = 0 then Q else insert p2 Q), insert (p1, i) K, ?_, ?_, ?_⟩
    · intro x hx
      by_cases hx1 : x.1 = p1
      · exact ⟨p1, mem_insert_self _ _, x.2, by rw [hx1]⟩
      by_cases hx2 : x.1 = p2
      · by_cases h0 : tc ed S p2 = 0
        · have hxn : ¬ IsTerm ed S x := by
            intro hT
            have hmem : x.2 ∈ ((univ : Finset (Fin 2)).filter fun k => IsTerm ed S (p2, k)) := by
              refine mem_filter.2 ⟨mem_univ _, ?_⟩
              have hxeq : x = (p2, x.2) := Prod.ext hx2 rfl
              rw [← hxeq]; exact hT
            unfold tc at h0
            rw [card_eq_zero] at h0
            rw [h0] at hmem
            simp at hmem
          simp only [IsTerm, not_forall] at hxn
          obtain ⟨z, hz, hze, hzx⟩ := hxn
          by_cases hz1 : z.1 = p1
          · exact ⟨p1, mem_insert_self _ _, z.2, by rw [← hze, hz1]⟩
          · have hz2 : z.1 ≠ p2 := by
              intro hz2
              have e : ed x.1 z.2 = ed x.1 x.2 := by
                have := hze
                rw [hz2, ← hx2] at this
                exact this
              exact hzx (Prod.ext (hz2.trans hx2.symm) (same_pair hne e))
            obtain ⟨q, hq, k, hk⟩ :=
              hQ z (mem_ends.2 (mem_erase.2 ⟨hz2, mem_erase.2 ⟨hz1, mem_ends.1 hz⟩⟩))
            refine ⟨q, mem_insert_of_mem ?_, k, hk.trans hze⟩
            rw [if_pos h0]; exact hq
        · refine ⟨p2, mem_insert_of_mem ?_, x.2, by rw [hx2]⟩
          rw [if_neg h0]; exact mem_insert_self _ _
      · obtain ⟨q, hq, k, hk⟩ :=
          hQ x (mem_ends.2 (mem_erase.2 ⟨hx2, mem_erase.2 ⟨hx1, mem_ends.1 hx⟩⟩))
        refine ⟨q, mem_insert_of_mem ?_, k, hk⟩
        split_ifs
        · exact hq
        · exact mem_insert_of_mem hq
    · intro p hp
      by_cases h1 : p = p1
      · exact ⟨(p1, i), mem_insert_self _ _, Or.inl h1.symm⟩
      by_cases h2 : p = p2
      · exact ⟨(p1, i), mem_insert_self _ _, Or.inr ⟨j, by rw [h2]; exact hye'⟩⟩
      · obtain ⟨k, hk, hk'⟩ := hK p (mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, hp⟩⟩)
        exact ⟨k, mem_insert_of_mem hk, hk'⟩
    · have hK1 := card_insert_le (p1, i) K
      have hQ1 := card_insert_le p1 (if tc ed S p2 = 0 then Q else insert p2 Q)
      have hQ2 := card_insert_le p2 Q
      have h22 := tc_le_two (ed := ed) S p2
      split_ifs at hQ1 ⊢ with h0
      · rcases ht1 with hall | h1 <;> omega
      · rcases ht1 with hall | h1
        · exact absurd (hall p2 hp2) h0
        · omega

end IdentifyingCodeEquality.Peeling

#print axioms IdentifyingCodeEquality.Peeling.peel
