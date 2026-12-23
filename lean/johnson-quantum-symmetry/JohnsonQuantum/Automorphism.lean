import JohnsonQuantum.TheoremE
import Mathlib.Algebra.Order.Group.End
import Mathlib.GroupTheory.NoncommCoprod

/-!
# Automorphisms of the graphs of Theorem E

An automorphism is induced by a permutation of the ground set, followed in
some cases with `n = 2 r` by complementation.
-/

namespace JohnsonQuantum

open Finset Matrix

variable {n r : ℕ}

/-- An `s`-set avoiding a set `F`. -/
private lemma exists_avoid (F : Finset (Fin n)) (s : ℕ) (h : s + F.card ≤ n) :
    ∃ t : Finset (Fin n), t.card = s ∧ Disjoint t F := by
  have : s ≤ Fᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨t, ht, hc⟩ := exists_subset_card_eq this
  exact ⟨t, hc, disjoint_left.2 fun a ha => mem_compl.1 (ht ha)⟩

/-- **U1.** If all sums of `c` over `r`-sets are `0` or `1`, both taken, then they test one point. -/
private theorem sum_dichotomy (hr : 2 ≤ r) (hrn : r + 2 ≤ n) (c : Fin n → ℂ)
    (h01 : ∀ y : KSet n r, ∑ i ∈ y.1, c i = 0 ∨ ∑ i ∈ y.1, c i = 1)
    (h0 : ∃ y : KSet n r, ∑ i ∈ y.1, c i = 0) (h1 : ∃ y : KSet n r, ∑ i ∈ y.1, c i = 1) :
    ∃ a : Fin n, (∀ y : KSet n r, ∑ i ∈ y.1, c i = if a ∈ y.1 then 1 else 0) ∨
      (∀ y : KSet n r, ∑ i ∈ y.1, c i = if a ∈ y.1 then 0 else 1) := by
  classical
  -- exchanging one element
  have one : ∀ i k : Fin n, c i - c k = 0 ∨ c i - c k = 1 ∨ c i - c k = -1 := by
    intro i k
    by_cases hik : i = k
    · simp [hik]
    obtain ⟨t, ht, hd⟩ := exists_avoid {i, k} (r - 1) (by rw [card_pair hik]; omega)
    have hi : i ∉ t := fun h => disjoint_left.1 hd h (by simp)
    have hk : k ∉ t := fun h => disjoint_left.1 hd h (by simp)
    have A := h01 ⟨insert i t, by rw [card_insert_of_notMem hi]; omega⟩
    have B := h01 ⟨insert k t, by rw [card_insert_of_notMem hk]; omega⟩
    simp only [sum_insert hi, sum_insert hk] at A B
    have e : c i - c k = (c i + ∑ x ∈ t, c x) - (c k + ∑ x ∈ t, c x) := by ring
    rcases A with A | A <;> rcases B with B | B <;> rw [e, A, B] <;> norm_num
  -- exchanging two elements
  have two : ∀ i l k m : Fin n, i ≠ l → i ≠ k → i ≠ m → l ≠ k → l ≠ m → k ≠ m →
      (c i + c l) - (c k + c m) = 0 ∨ (c i + c l) - (c k + c m) = 1 ∨
        (c i + c l) - (c k + c m) = -1 := by
    intro i l k m il ik im lk lm km
    have h4 : ({i, l, k, m} : Finset (Fin n)).card = 4 := by
      rw [card_insert_of_notMem (by simp [il, ik, im]),
        card_insert_of_notMem (by simp [lk, lm]), card_pair km]
    obtain ⟨t, ht, hd⟩ := exists_avoid {i, l, k, m} (r - 2) (by rw [h4]; omega)
    have hn : ∀ a ∈ ({i, l, k, m} : Finset (Fin n)), a ∉ t := fun a ha h =>
      disjoint_left.1 hd h ha
    have hi := hn i (by simp)
    have hl := hn l (by simp)
    have hk := hn k (by simp)
    have hm := hn m (by simp)
    have hi' : i ∉ insert l t := by simp [il, hi]
    have hk' : k ∉ insert m t := by simp [km, hk]
    have A := h01 ⟨insert i (insert l t), by
      rw [card_insert_of_notMem hi', card_insert_of_notMem hl]; omega⟩
    have B := h01 ⟨insert k (insert m t), by
      rw [card_insert_of_notMem hk', card_insert_of_notMem hm]; omega⟩
    simp only [sum_insert hi', sum_insert hl, sum_insert hk', sum_insert hm] at A B
    have e : (c i + c l) - (c k + c m)
        = (c i + (c l + ∑ x ∈ t, c x)) - (c k + (c m + ∑ x ∈ t, c x)) := by ring
    rcases A with A | A <;> rcases B with B | B <;> rw [e, A, B] <;> norm_num
  -- `c` is not constant
  have nc : ∃ i k, c i - c k = 1 := by
    by_contra H
    have const : ∀ i k, c i = c k := by
      intro i k
      rcases one i k with h | h | h
      · exact sub_eq_zero.1 h
      · exact absurd ⟨i, k, h⟩ H
      · exact absurd ⟨k, i, by rw [← neg_sub, h, neg_neg]⟩ H
    obtain ⟨y, hy⟩ := h0
    obtain ⟨z, hz⟩ := h1
    have i0 : Fin n := ⟨0, by omega⟩
    rw [sum_congr rfl fun i _ => const i i0, sum_const, y.2] at hy
    rw [sum_congr rfl fun i _ => const i i0, sum_const, z.2] at hz
    exact zero_ne_one (hy.symm.trans hz)
  obtain ⟨p, q, hpq⟩ := nc
  set t := c q with ht
  have hp : c p = t + 1 := by rw [← hpq]; ring
  have dich : ∀ i, c i = t ∨ c i = t + 1 := by
    intro i
    rcases one i q with h | h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (by rw [ht, ← h]; ring)
    · exfalso
      have hi : c i = t - 1 := by linear_combination h
      rcases one i p with h' | h' | h' <;> rw [hi, hp] at h' <;> ring_nf at h' <;> norm_num at h'
  -- one of the two values is taken once
  have once : (∀ i, c i = t + 1 → i = p) ∨ (∀ i, c i = t → i = q) := by
    by_contra H
    rw [not_or] at H
    obtain ⟨H1, H2⟩ := H
    push Not at H1 H2
    obtain ⟨l, hl, lp⟩ := H1
    obtain ⟨m, hm, mq⟩ := H2
    have ne : ∀ a b : Fin n, c a = t + 1 → c b = t → a ≠ b := by
      rintro a b ha hb rfl
      rw [ha] at hb
      exact one_ne_zero (add_left_cancel (hb.trans (add_zero t).symm))
    have := two p l q m lp.symm (ne _ _ hp ht.symm) (ne _ _ hp hm) (ne _ _ hl ht.symm)
      (ne _ _ hl hm) mq.symm
    rw [hp, hl, hm, ← ht] at this
    ring_nf at this
    norm_num at this
  have key : ∀ (a : Fin n) (s e : ℂ), (∀ i, c i = s + if i = a then e else 0) →
      ∀ y : KSet n r, ∑ i ∈ y.1, c i = r * s + if a ∈ y.1 then e else 0 := by
    intro a s e h y
    rw [sum_congr rfl fun i _ => h i, sum_add_distrib, sum_const, y.2, nsmul_eq_mul,
      sum_ite_eq']
  have fin : ∀ (a : Fin n) (u v : ℂ),
      (∀ y : KSet n r, ∑ i ∈ y.1, c i = if a ∈ y.1 then u else v) →
      (∀ y : KSet n r, ∑ i ∈ y.1, c i = if a ∈ y.1 then 1 else 0) ∨
      (∀ y : KSet n r, ∑ i ∈ y.1, c i = if a ∈ y.1 then 0 else 1) := by
    intro a u v h
    obtain ⟨y, hy⟩ := h0
    obtain ⟨z, hz⟩ := h1
    rw [h] at hy hz
    by_cases ay : a ∈ y.1 <;> by_cases az : a ∈ z.1 <;>
      simp only [ay, az, if_true, if_false] at hy hz
    · exact absurd (hy.symm.trans hz) zero_ne_one
    · exact Or.inr fun w => by rw [h, hy, hz]
    · exact Or.inl fun w => by rw [h, hy, hz]
    · exact absurd (hy.symm.trans hz) zero_ne_one
  rcases once with h | h
  · refine ⟨p, fin p (r * t + 1) (r * t) fun y => ?_⟩
    rw [key p t 1 (fun i => ?_) y]
    · split_ifs <;> simp
    split_ifs with hi
    · rw [hi, hp]
    · rw [add_zero]; exact (dich i).resolve_right fun H => hi (h i H)
  · refine ⟨q, fin q (r * (t + 1) + -1) (r * (t + 1)) fun y => ?_⟩
    rw [key q (t + 1) (-1) (fun i => ?_) y]
    · split_ifs <;> simp
    split_ifs with hi
    · rw [hi, ← ht]; ring
    · rw [add_zero]; exact (dich i).resolve_left fun H => hi (h i H)

/-- The number of `r`-sets containing `A` and avoiding `C`. -/
private theorem card_kset_subset_disjoint (A C : Finset (Fin n)) (h : Disjoint A C) (hA : A.card ≤ r) :
    (univ.filter fun x : KSet n r => A ⊆ x.1 ∧ Disjoint C x.1).card
      = (n - A.card - C.card).choose (r - A.card) := by
  have e : (n - A.card - C.card) = (A ∪ C)ᶜ.card := by
    rw [card_compl, Fintype.card_fin, card_union_of_disjoint h, Nat.sub_sub]
  have dA : ∀ s ∈ (A ∪ C)ᶜ.powersetCard (r - A.card), Disjoint s A ∧ Disjoint s C := by
    intro s hs
    have hs := (mem_powersetCard.1 hs).1
    exact ⟨disjoint_left.2 fun a ha hA => mem_compl.1 (hs ha) (mem_union_left _ hA),
      disjoint_left.2 fun a ha hC => mem_compl.1 (hs ha) (mem_union_right _ hC)⟩
  rw [e, ← card_powersetCard]
  symm
  refine card_bij (fun s hs => ⟨s ∪ A, ?_⟩) (fun s hs => ?_) (fun s hs t ht E => ?_)
    (fun x hx => ?_)
  · rw [card_union_of_disjoint (dA s hs).1, (mem_powersetCard.1 hs).2]; omega
  · exact mem_filter.2 ⟨mem_univ _, subset_union_right,
      disjoint_union_right.2 ⟨(dA s hs).2.symm, h.symm⟩⟩
  · have E : s ∪ A = t ∪ A := congrArg Subtype.val E
    rw [← union_sdiff_cancel_right (dA s hs).1, E, union_sdiff_cancel_right (dA t ht).1]
  · obtain ⟨-, hAx, hC⟩ := mem_filter.1 hx
    refine ⟨x.1 \ A, mem_powersetCard.2 ⟨fun a ha => ?_, ?_⟩,
      Subtype.ext (sdiff_union_of_subset hAx)⟩
    · rw [mem_sdiff] at ha
      rw [mem_compl, mem_union, not_or]
      exact ⟨ha.2, fun hc => disjoint_left.1 hC hc ha.1⟩
    · rw [card_sdiff_of_subset hAx, x.2]

/-- **U2–U4.** A bijection of `r`-sets preserving intersection sizes comes from a permutation,
possibly followed by complementation. -/
private theorem perm_of_inter (hr : 2 ≤ r) (hrn : r + 2 ≤ n) (g : KSet n r ≃ KSet n r)
    (hg : ∀ x z, ((g x).1 ∩ (g z).1).card = (x.1 ∩ z.1).card) :
    (∃ π : Equiv.Perm (Fin n), ∀ x, (g x).1 = x.1.map π.toEmbedding) ∨
      (n = 2 * r ∧ ∃ π : Equiv.Perm (Fin n), ∀ x, (g x).1 = (x.1.map π.toEmbedding)ᶜ) := by
  classical
  let u : Matrix (KSet n r) (KSet n r) ℂ := Matrix.of fun y x => if g x = y then 1 else 0
  have hu : IsMagicUnitary u := by
    refine ⟨fun x y => ?_, fun y => ?_, fun x => ?_⟩
    · simp only [u, of_apply]
      split_ifs
      exacts [IsStarProjection.one _, IsStarProjection.zero _]
    · simp only [u, of_apply, ← g.eq_symm_apply]
      rw [sum_ite_eq']; simp
    · simp only [u, of_apply]
      rw [sum_ite_eq]; simp
  have hl : Loc u fun x z => (x.1 ∩ z.1).card := by
    intro x y z w hne
    simp only [u, of_apply]
    split_ifs with h1 h2
    · exact absurd (by rw [← h1, ← h2]; exact (hg y w).symm) hne.symm
    all_goals simp
  obtain ⟨v, hv⟩ := exists_compression (by omega) (by omega) hu hl
  have col : ∀ (y : KSet n r) (j : Fin n),
      ∑ i ∈ y.1, v i j = if j ∈ (g.symm y).1 then 1 else 0 := by
    intro y j
    rw [← hv.left y j]
    simp only [u, of_apply, ← g.eq_symm_apply]
    rw [sum_ite_eq']
    simp only [mem_filter, mem_univ, true_and]
  -- there are `r`-sets containing `A` and avoiding `C`
  have ex : ∀ A C : Finset (Fin n), Disjoint A C → A.card ≤ r → r + C.card ≤ n →
      ∃ x : KSet n r, A ⊆ x.1 ∧ Disjoint C x.1 := by
    intro A C h hA hC
    have : 0 < (univ.filter fun x : KSet n r => A ⊆ x.1 ∧ Disjoint C x.1).card := by
      rw [card_kset_subset_disjoint A C h hA]
      have := card_union_of_disjoint h
      have := (A ∪ C).card_le_univ
      rw [Fintype.card_fin] at this
      exact Nat.choose_pos (by omega)
    obtain ⟨x, hx⟩ := card_pos.1 this
    exact ⟨x, (mem_filter.1 hx).2⟩
  have sep : ∀ j k : Fin n, j ≠ k → ∃ x : KSet n r, j ∈ x.1 ∧ k ∉ x.1 := by
    intro j k h
    obtain ⟨x, h1, h2⟩ := ex {j} {k} (by simpa using h) (by simp; omega) (by simp; omega)
    exact ⟨x, by simpa using h1, by simpa using h2⟩
  have U2 : ∀ j : Fin n, ∃ a : Fin n,
      (∀ x, j ∈ x.1 ↔ a ∈ (g x).1) ∨ (∀ x, j ∈ x.1 ↔ a ∉ (g x).1) := by
    intro j
    have h01 : ∀ y : KSet n r, ∑ i ∈ y.1, v i j = 0 ∨ ∑ i ∈ y.1, v i j = 1 := by
      intro y; rw [col]; split_ifs <;> simp
    have h0 : ∃ y : KSet n r, ∑ i ∈ y.1, v i j = 0 := by
      obtain ⟨x, -, h⟩ := ex ∅ {j} (disjoint_empty_left _) (by simp) (by simp; omega)
      refine ⟨g x, ?_⟩
      rw [col, g.symm_apply_apply, if_neg (by simpa using h)]
    have h1 : ∃ y : KSet n r, ∑ i ∈ y.1, v i j = 1 := by
      obtain ⟨x, h, -⟩ := ex {j} ∅ (disjoint_empty_right _) (by simp; omega) (by simp; omega)
      refine ⟨g x, ?_⟩
      rw [col, g.symm_apply_apply, if_pos (by simpa using h)]
    obtain ⟨a, h | h⟩ := sum_dichotomy hr hrn (fun i => v i j) h01 h0 h1
    · refine ⟨a, Or.inl fun x => ?_⟩
      have := h (g x)
      rw [col, g.symm_apply_apply] at this
      by_cases hj : j ∈ x.1 <;> by_cases ha : a ∈ (g x).1 <;> simp_all
    · refine ⟨a, Or.inr fun x => ?_⟩
      have := h (g x)
      rw [col, g.symm_apply_apply] at this
      by_cases hj : j ∈ x.1 <;> by_cases ha : a ∈ (g x).1 <;> simp_all
  choose a ha using U2
  have cnt : ∀ P : KSet n r → Prop, ∀ [DecidablePred P],
      (univ.filter fun x => P (g x)).card = (univ.filter P).card := by
    intro P _
    exact card_equiv g (by simp)
  have one : ∀ j : Fin n, (univ.filter fun x : KSet n r => j ∈ x.1).card
      = (n - 1).choose (r - 1) := by
    intro j
    have := card_kset_subset_disjoint (r := r) {j} ∅ (disjoint_empty_right _) (by simp; omega)
    simpa using this
  have none : ∀ j : Fin n, (univ.filter fun x : KSet n r => j ∉ x.1).card
      = (n - 1).choose r := by
    intro j
    have := card_kset_subset_disjoint (r := r) ∅ {j} (disjoint_empty_left _) (by simp)
    simpa using this
  have bal : ∀ j, (∀ x, j ∈ x.1 ↔ a j ∉ (g x).1) → n = 2 * r := by
    intro j h
    have e : (n - 1).choose (r - 1) = (n - 1).choose r := by
      rw [← one j, ← none (a j), ← cnt fun y => a j ∉ y.1]
      exact congrArg card (filter_congr fun x _ => h x)
    have key := Nat.choose_succ_right_eq (n - 1) (r - 1)
    rw [show r - 1 + 1 = r by omega, ← e] at key
    have := Nat.eq_of_mul_eq_mul_left (Nat.choose_pos (by omega : r - 1 ≤ n - 1)) key
    omega
  have same : ∀ j k : Fin n, (∀ x, j ∈ x.1 ↔ a j ∈ (g x).1) →
      (∀ x, k ∈ x.1 ↔ a k ∉ (g x).1) → False := by
    intro j k hj hk
    have he := bal k hk
    have jk : j ≠ k := by
      rintro rfl
      obtain ⟨x, -, -⟩ := ex ∅ ∅ (disjoint_empty_left _) (by simp) (by simp; omega)
      have h1 := hj x
      have h2 := hk x
      by_cases hm : j ∈ x.1
      · exact h2.1 hm (h1.1 hm)
      · exact hm (h2.2 fun h => hm (h1.2 h))
    have c2 : (univ.filter fun x : KSet n r => j ∈ x.1 ∧ k ∈ x.1).card
        = (n - 2).choose (r - 2) := by
      have := card_kset_subset_disjoint (r := r) {j, k} ∅ (disjoint_empty_right _)
        (by rw [card_pair jk]; omega)
      rw [card_pair jk] at this
      simpa [insert_subset_iff] using this
    have e : (univ.filter fun x : KSet n r => j ∈ x.1 ∧ k ∈ x.1).card
        = (univ.filter fun y : KSet n r => a j ∈ y.1 ∧ a k ∉ y.1).card := by
      rw [← cnt fun y => a j ∈ y.1 ∧ a k ∉ y.1]
      exact congrArg card (filter_congr fun x _ => and_congr (hj x) (hk x))
    rw [c2] at e
    have pos : 0 < (n - 2).choose (r - 2) := Nat.choose_pos (by omega)
    by_cases haa : a j = a k
    · rw [haa] at e
      simp only [and_not_self, filter_false, card_empty] at e
      omega
    have c3 : (univ.filter fun y : KSet n r => a j ∈ y.1 ∧ a k ∉ y.1).card
        = (n - 2).choose (r - 1) := by
      have := card_kset_subset_disjoint (r := r) {a j} {a k} (by simpa using haa)
        (by simp; omega)
      simpa [Nat.sub_sub] using this
    rw [c3] at e
    have key := Nat.choose_succ_right_eq (n - 2) (r - 2)
    rw [show r - 2 + 1 = r - 1 by omega, ← e,
      show n - 2 - (r - 2) = r by omega] at key
    have := Nat.eq_of_mul_eq_mul_left pos key
    omega
  have inj : ∀ j k : Fin n, a j = a k → (∀ x : KSet n r, j ∈ x.1 ↔ k ∈ x.1) → j = k := by
    intro j k _ h
    by_contra hjk
    obtain ⟨x, h1, h2⟩ := sep j k hjk
    exact h2 ((h x).1 h1)
  have finish : Function.Injective a → ∃ π : Equiv.Perm (Fin n), ∀ j, π j = a j := fun h =>
    ⟨Equiv.ofBijective a (Finite.injective_iff_bijective.1 h), fun _ => rfl⟩
  have i0 : Fin n := ⟨0, by omega⟩
  rcases ha i0 with h0 | h0
  · have all : ∀ j x, j ∈ x.1 ↔ a j ∈ (g x).1 := fun j =>
      (ha j).elim id fun h => (same i0 j h0 h).elim
    obtain ⟨π, hπ⟩ := finish fun j k e =>
      inj j k e fun x => by rw [all j x, all k x, e]
    refine Or.inl ⟨π, fun x => ?_⟩
    ext b
    obtain ⟨j, rfl⟩ := π.surjective b
    rw [show π j ∈ x.1.map π.toEmbedding ↔ j ∈ x.1 from mem_map' _, hπ, ← all j x]
  · have all : ∀ j x, j ∈ x.1 ↔ a j ∉ (g x).1 := fun j =>
      (ha j).elim (fun h => (same j i0 h h0).elim) id
    obtain ⟨π, hπ⟩ := finish fun j k e =>
      inj j k e fun x => by rw [all j x, all k x, e]
    refine Or.inr ⟨bal i0 h0, π, fun x => ?_⟩
    ext b
    obtain ⟨j, rfl⟩ := π.surjective b
    rw [mem_compl, show π j ∈ x.1.map π.toEmbedding ↔ j ∈ x.1 from mem_map' _, hπ, all j x,
      not_not]

/-- Complementation of `r`-sets when `n = 2 r`. -/
def complMap (he : n = 2 * r) : Equiv.Perm (KSet n r) :=
  Function.Involutive.toPerm
    (fun x => ⟨x.1ᶜ, by rw [card_compl, Fintype.card_fin, x.2]; omega⟩)
    (fun x => Subtype.ext (compl_compl x.1))

@[simp] lemma complMap_val (he : n = 2 * r) (x : KSet n r) : (complMap he x).1 = x.1ᶜ := rfl

private lemma card_compl_inter (he : n = 2 * r) (x y : KSet n r) :
    (x.1ᶜ ∩ y.1ᶜ).card = (x.1 ∩ y.1).card := by
  have h := card_union_add_card_inter x.1 y.1
  rw [x.2, y.2] at h
  rw [← compl_union, card_compl, Fintype.card_fin]
  omega

/-- There is an `r`-set through two given points. -/
private lemma exists_through (hr : 2 ≤ r) (hrn : r ≤ n) (j k : Fin n) :
    ∃ x : KSet n r, j ∈ x.1 ∧ k ∈ x.1 := by
  have h2 : ({j, k} : Finset (Fin n)).card ≤ r := card_le_two.trans hr
  obtain ⟨s, hs, hc⟩ := exists_superset_card_eq h2 (by simpa using hrn)
  exact ⟨⟨s, hc⟩, hs (by simp), hs (by simp)⟩

/-- There is an `r`-set through one point and avoiding another. -/
private lemma exists_sep (hr : 1 ≤ r) (hrn : r + 1 ≤ n) {j k : Fin n} (h : j ≠ k) :
    ∃ x : KSet n r, j ∈ x.1 ∧ k ∉ x.1 := by
  have h1 : ({j} : Finset (Fin n)) ⊆ {k}ᶜ := by simpa [eq_comm] using h
  obtain ⟨s, hs, hsk, hc⟩ := exists_subsuperset_card_eq h1 (n := r) (by simpa using hr)
    (by rw [card_compl, Fintype.card_fin, card_singleton]; omega)
  exact ⟨⟨s, hc⟩, hs (by simp), fun hk => by simpa using hsk hk⟩

private lemma permKSet_injective (hr : 1 ≤ r) (hrn : r + 1 ≤ n) {π : Equiv.Perm (Fin n)}
    (h : ∀ x : KSet n r, permKSet π x = x) : π = 1 := by
  ext1 j
  by_contra hj
  obtain ⟨x, h1, h2⟩ := exists_sep hr hrn (Ne.symm hj)
  apply h2
  rw [← h x]
  exact (mem_map' _).2 h1

private lemma permKSet_ne_compl (hr : 2 ≤ r) (hrn : r ≤ n) (he : n = 2 * r)
    (π : Equiv.Perm (Fin n)) : ¬ ∀ x : KSet n r, permKSet π (complMap he x) = x := by
  intro h
  have j : Fin n := ⟨0, by omega⟩
  obtain ⟨x, h1, h2⟩ := exists_through hr hrn j (π j)
  have h3 : π j ∈ (permKSet π (complMap he x)).1 := by rw [h x]; exact h2
  exact mem_compl.1 ((mem_map' _).1 h3) h1

section
variable {G : SimpleGraph (KSet n r)}

/-- A bijection preserving intersection sizes is an automorphism of a scheme graph. -/
private lemma adj_iff_of_inter {a : ℕ → Prop}
    (ha : ∀ x y, G.Adj x y ↔ x ≠ y ∧ a (x.1 ∩ y.1).card) (g : KSet n r ≃ KSet n r)
    (hg : ∀ x y, ((g x).1 ∩ (g y).1).card = (x.1 ∩ y.1).card) (x y : KSet n r) :
    G.Adj (g x) (g y) ↔ G.Adj x y := by
  rw [ha, ha, hg, g.injective.ne_iff]

private lemma aut_perm (hr : 2 ≤ r) (hrn : r + 2 ≤ n)
    (hiff : ∀ g : KSet n r ≃ KSet n r, (∀ x y, G.Adj (g x) (g y) ↔ G.Adj x y) ↔
      (∃ π : Equiv.Perm (Fin n), ∀ x, (g x).1 = x.1.map π.toEmbedding) ∨
      (n = 2 * r ∧ ∃ π : Equiv.Perm (Fin n), ∀ x, (g x).1 = (x.1.map π.toEmbedding)ᶜ))
    (hne : n ≠ 2 * r) :
    ∃ e : Equiv.Perm (Fin n) ≃* (G ≃g G), ∀ π x, (e π x).1 = x.1.map π.toEmbedding := by
  have adj : ∀ (π : Equiv.Perm (Fin n)) x y,
      G.Adj (permKSet π x) (permKSet π y) ↔ G.Adj x y := fun π =>
    (hiff _).2 (Or.inl ⟨π, fun _ => rfl⟩)
  let φ : Equiv.Perm (Fin n) →* (G ≃g G) := MonoidHom.mk'
    (fun π => ⟨permKSet π, adj π _ _⟩) fun π σ => by
      refine RelIso.ext fun x => Subtype.ext ?_
      show x.1.map (π * σ).toEmbedding = (x.1.map σ.toEmbedding).map π.toEmbedding
      rw [Finset.map_map]; rfl
  refine ⟨MulEquiv.ofBijective φ ⟨?_, fun f => ?_⟩, fun _ _ => rfl⟩
  · rw [injective_iff_map_eq_one]
    intro π h
    exact permKSet_injective (r := r) (by omega) (by omega) fun x => DFunLike.congr_fun h x
  · rcases (hiff f.toEquiv).1 (fun x y => f.map_rel_iff) with ⟨π, h⟩ | ⟨he, -⟩
    · exact ⟨π, RelIso.ext fun x => Subtype.ext (h x).symm⟩
    · exact absurd he hne

private lemma aut_perm_balanced (hr : 2 ≤ r) (hrn : r + 2 ≤ n)
    (hiff : ∀ g : KSet n r ≃ KSet n r, (∀ x y, G.Adj (g x) (g y) ↔ G.Adj x y) ↔
      (∃ π : Equiv.Perm (Fin n), ∀ x, (g x).1 = x.1.map π.toEmbedding) ∨
      (n = 2 * r ∧ ∃ π : Equiv.Perm (Fin n), ∀ x, (g x).1 = (x.1.map π.toEmbedding)ᶜ))
    (he : n = 2 * r) :
    ∃ e : Equiv.Perm (Fin n) × Multiplicative (ZMod 2) ≃* (G ≃g G),
      (∀ π x, (e (π, 1) x).1 = x.1.map π.toEmbedding) ∧
      ∀ x, (e (1, Multiplicative.ofAdd 1) x).1 = x.1ᶜ := by
  have adj : ∀ (π : Equiv.Perm (Fin n)) x y,
      G.Adj (permKSet π x) (permKSet π y) ↔ G.Adj x y := fun π =>
    (hiff _).2 (Or.inl ⟨π, fun _ => rfl⟩)
  have adjc : ∀ x y, G.Adj (complMap he x) (complMap he y) ↔ G.Adj x y :=
    (hiff _).2 (Or.inr ⟨he, 1, fun x => by
      show x.1ᶜ = (x.1.map (Function.Embedding.refl _))ᶜ
      rw [map_refl]⟩)
  let φ : Equiv.Perm (Fin n) →* (G ≃g G) := MonoidHom.mk'
    (fun π => ⟨permKSet π, adj π _ _⟩) fun π σ => by
      refine RelIso.ext fun x => Subtype.ext ?_
      show x.1.map (π * σ).toEmbedding = (x.1.map σ.toEmbedding).map π.toEmbedding
      rw [Finset.map_map]; rfl
  let c : G ≃g G := ⟨complMap he, adjc _ _⟩
  have cc : c * c = 1 := RelIso.ext fun x => Subtype.ext (compl_compl x.1)
  have two : ∀ s : Multiplicative (ZMod 2), s = 1 ∨ s = Multiplicative.ofAdd 1 := by decide
  have tt : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by
    decide
  have t1 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
  let ψ : Multiplicative (ZMod 2) →* (G ≃g G) := MonoidHom.mk'
    (fun s => if s = 1 then 1 else c) fun s t => by
      rcases two s with rfl | rfl <;> rcases two t with rfl | rfl <;>
        simp [t1, tt, cc]
  have cψ : ψ (Multiplicative.ofAdd 1) = c := by
    show (if (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) = 1 then (1 : G ≃g G) else c) = c
    exact if_neg t1
  have comm : ∀ π s, Commute (φ π) (ψ s) := by
    intro π s
    rcases two s with rfl | rfl
    · rw [map_one]; exact Commute.one_right _
    rw [cψ]
    refine RelIso.ext fun x => Subtype.ext ?_
    show (x.1ᶜ).map π.toEmbedding = (x.1.map π.toEmbedding)ᶜ
    ext b
    obtain ⟨j, rfl⟩ := π.surjective b
    rw [mem_compl, show π j ∈ (x.1ᶜ).map π.toEmbedding ↔ j ∈ x.1ᶜ from mem_map' _,
      show π j ∈ x.1.map π.toEmbedding ↔ j ∈ x.1 from mem_map' _, mem_compl]
  refine ⟨MulEquiv.ofBijective (φ.noncommCoprod ψ comm) ⟨?_, fun f => ?_⟩, fun π x => ?_,
    fun x => ?_⟩
  · rw [injective_iff_map_eq_one]
    rintro ⟨π, s⟩ h
    rw [MonoidHom.noncommCoprod_apply] at h
    rcases two s with rfl | rfl
    · rw [map_one, mul_one] at h
      rw [permKSet_injective (r := r) (π := π) (by omega) (by omega) fun x => DFunLike.congr_fun h x]
      rfl
    · rw [cψ] at h
      exact (permKSet_ne_compl hr (by omega) he π fun x => DFunLike.congr_fun h x).elim
  · rcases (hiff f.toEquiv).1 (fun x y => f.map_rel_iff) with ⟨π, h⟩ | ⟨-, π, h⟩
    · refine ⟨(π, 1), ?_⟩
      rw [MonoidHom.noncommCoprod_apply, map_one, mul_one]
      exact RelIso.ext fun x => Subtype.ext (h x).symm
    · refine ⟨(π, Multiplicative.ofAdd 1), ?_⟩
      rw [MonoidHom.noncommCoprod_apply, (comm _ _).eq,
        cψ]
      exact RelIso.ext fun x => Subtype.ext (h x).symm
  · show (φ.noncommCoprod ψ comm (π, 1) x).1 = _
    rw [MonoidHom.noncommCoprod_apply, map_one, mul_one]
    rfl
  · show (φ.noncommCoprod ψ comm (1, Multiplicative.ofAdd 1) x).1 = _
    rw [MonoidHom.noncommCoprod_apply, map_one, one_mul, cψ]
    rfl

end

/-- **Theorem E, automorphisms.** -/
theorem automorphism_iff {n r : ℕ} (hr : 2 ≤ r) (hrn : r + 2 ≤ n) (hn : 5 ≤ n)
    (G : SimpleGraph (KSet n r)) [DecidableRel G.Adj] (hG : IsSchemeGraph G) (θ : ℝ)
    (h1 : ∀ φ : KSet n 1 → ℝ, IsHarmonic φ → G.adjMatrix ℝ *ᵥ lift r φ = θ • lift r φ)
    (hj : ∀ j, 2 ≤ j → j ≤ min r (n - r) → ∀ φ : KSet n j → ℝ, IsHarmonic φ → lift r φ ≠ 0 →
      G.adjMatrix ℝ *ᵥ lift r φ ≠ θ • lift r φ)
    (g : KSet n r ≃ KSet n r) :
    (∀ x y, G.Adj (g x) (g y) ↔ G.Adj x y) ↔
      (∃ π : Equiv.Perm (Fin n), ∀ x, (g x).1 = x.1.map π.toEmbedding) ∨
      (n = 2 * r ∧ ∃ π : Equiv.Perm (Fin n), ∀ x, (g x).1 = (x.1.map π.toEmbedding)ᶜ) := by
  classical
  constructor
  · intro hg
    refine perm_of_inter hr hrn g fun x y => ?_
    let u : Matrix (KSet n r) (KSet n r) ℂ := Matrix.of fun y x => if g x = y then 1 else 0
    have hu : IsMagicUnitary u := by
      refine ⟨fun x y => ?_, fun y => ?_, fun x => ?_⟩
      · simp only [u, of_apply]
        split_ifs
        exacts [IsStarProjection.one _, IsStarProjection.zero _]
      · simp only [u, of_apply, ← g.eq_symm_apply]
        rw [sum_ite_eq']; simp
      · simp only [u, of_apply]
        rw [sum_ite_eq]; simp
    have e : (algebraMap ℝ ℂ).mapMatrix (G.adjMatrix ℝ) = G.adjMatrix ℂ := by
      ext a b
      simp only [RingHom.mapMatrix_apply, map_apply, SimpleGraph.adjMatrix_apply,
        apply_ite (algebraMap ℝ ℂ), map_one, map_zero]
    have hcomm : Commute u ((algebraMap ℝ ℂ).mapMatrix (G.adjMatrix ℝ)) := by
      rw [e]
      ext a b
      have h1 : (u * G.adjMatrix ℂ) a b = G.adjMatrix ℂ (g.symm a) b := by
        simp only [mul_apply, u, of_apply, ← g.eq_symm_apply, ite_mul, one_mul, zero_mul]
        rw [sum_ite_eq']; simp
      have h2 : (G.adjMatrix ℂ * u) a b = G.adjMatrix ℂ a (g b) := by
        simp only [mul_apply, u, of_apply, mul_ite, mul_one, mul_zero]
        rw [sum_ite_eq]; simp
      have h3 := hg (g.symm a) b
      rw [g.apply_symm_apply] at h3
      rw [h1, h2]
      simp only [SimpleGraph.adjMatrix_apply, h3]
    have hl := loc_inter_of_scheme hr hrn G hG θ h1 hj hu hcomm
    by_contra hne
    have := hl (g x) x (g y) y hne
    simp [u] at this
  · obtain ⟨a, ha⟩ := hG
    rintro (⟨π, h⟩ | ⟨he, π, h⟩)
    · refine adj_iff_of_inter ha g fun x y => ?_
      rw [h, h, ← map_inter, card_map]
    · refine adj_iff_of_inter ha g fun x y => ?_
      rw [h, h]
      exact (card_compl_inter he (permKSet π x) (permKSet π y)).trans (card_permKSet_inter π x y)

/-- For `n ≠ 2 r` the automorphisms are exactly the permutations of the ground set, acting
naturally. -/
theorem aut_mulEquiv {n r : ℕ} (hr : 2 ≤ r) (hrn : r + 2 ≤ n) (hn : 5 ≤ n)
    (G : SimpleGraph (KSet n r)) [DecidableRel G.Adj] (hG : IsSchemeGraph G) (θ : ℝ)
    (h1 : ∀ φ : KSet n 1 → ℝ, IsHarmonic φ → G.adjMatrix ℝ *ᵥ lift r φ = θ • lift r φ)
    (hj : ∀ j, 2 ≤ j → j ≤ min r (n - r) → ∀ φ : KSet n j → ℝ, IsHarmonic φ → lift r φ ≠ 0 →
      G.adjMatrix ℝ *ᵥ lift r φ ≠ θ • lift r φ)
    (hne : n ≠ 2 * r) :
    ∃ e : Equiv.Perm (Fin n) ≃* (G ≃g G), ∀ π x, (e π x).1 = x.1.map π.toEmbedding :=
  aut_perm hr hrn (automorphism_iff hr hrn hn G hG θ h1 hj) hne

/-- For `n = 2 r` complementation adds a commuting factor of order two. -/
theorem aut_mulEquiv_balanced {n r : ℕ} (hr : 2 ≤ r) (hrn : r + 2 ≤ n) (hn : 5 ≤ n)
    (G : SimpleGraph (KSet n r)) [DecidableRel G.Adj] (hG : IsSchemeGraph G) (θ : ℝ)
    (h1 : ∀ φ : KSet n 1 → ℝ, IsHarmonic φ → G.adjMatrix ℝ *ᵥ lift r φ = θ • lift r φ)
    (hj : ∀ j, 2 ≤ j → j ≤ min r (n - r) → ∀ φ : KSet n j → ℝ, IsHarmonic φ → lift r φ ≠ 0 →
      G.adjMatrix ℝ *ᵥ lift r φ ≠ θ • lift r φ)
    (he : n = 2 * r) :
    ∃ e : Equiv.Perm (Fin n) × Multiplicative (ZMod 2) ≃* (G ≃g G),
      (∀ π x, (e (π, 1) x).1 = x.1.map π.toEmbedding) ∧
      ∀ x, (e (1, Multiplicative.ofAdd 1) x).1 = x.1ᶜ :=
  aut_perm_balanced hr hrn (automorphism_iff hr hrn hn G hG θ h1 hj) he

end JohnsonQuantum
