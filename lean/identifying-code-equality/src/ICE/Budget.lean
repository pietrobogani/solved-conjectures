import ICE.Assembly
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Module `ICE.Budget` (S3): `budget` (L11b, with extra hypotheses `hconn`, `hK`) and `exists_alloc_le_one` (L12) for the definitions of `ICE.Assembly`. -/

namespace IdentifyingCodeEquality.Budget

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

section Helpers

variable (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V}

/-- Double counting with a "≥ k out, ≤ 1 in" relation. -/
lemma dc {α β : Type*} (s : Finset α) (t : Finset β) (r : α → β → Prop) (k : ℕ)
    (h1 : ∀ a ∈ s, ∃ S : Finset β, k ≤ S.card ∧ ∀ b ∈ S, b ∈ t ∧ r a b)
    (h2 : ∀ b ∈ t, ∀ a ∈ s, ∀ a' ∈ s, r a b → r a' b → a = a') :
    s.card * k ≤ t.card := by
  have := card_mul_le_card_mul (s := s) (t := t) (r := r) (m := k) (n := 1) ?_ ?_
  · simpa using this
  · intro a ha
    obtain ⟨S, hS, hS'⟩ := h1 a ha
    exact hS.trans (card_le_card fun b hb => mem_filter.2 (hS' b hb))
  · intro b hb
    exact card_le_one.2 fun a ha a' ha' =>
      h2 b hb a (mem_filter.1 ha).1 a' (mem_filter.1 ha').1 (mem_filter.1 ha).2 (mem_filter.1 ha').2

lemma twin_symm {u v : V} (h : IsTwin G u v) : IsTwin G v u := ⟨h.1.symm, h.2.symm⟩

lemma adj_twin {x y y' : V} (h : IsTwin G y y') (hx : G.Adj x y) : G.Adj x y' := by
  have h1 : x ∈ G.neighborFinset y := (mem_neighborFinset _ _ _).2 hx.symm
  rw [h.2] at h1
  exact ((mem_neighborFinset _ _ _).1 h1).symm

lemma internal_unique (hcub : G.IsRegularOfDegree 3) (hA : IsMaxCut G A) {v a b : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (sa : a ∈ A ↔ v ∈ A) (sb : b ∈ A ↔ v ∈ A) : a = b := by
  have := card_internal_le_one G hcub hA v
  exact card_le_one.1 this a (mem_filter.2 ⟨(mem_neighborFinset _ _ _).2 ha, sa⟩) b
    (mem_filter.2 ⟨(mem_neighborFinset _ _ _).2 hb, sb⟩)

lemma not_good_of_internal {v a : V} (ha : G.Adj v a) (sa : a ∈ A ↔ v ∈ A) :
    ¬IsGood G A v := by
  intro hg
  exact (filter_eq_empty_iff.1 hg) ((mem_neighborFinset _ _ _).2 ha) sa

lemma cross_of_good {v a : V} (hg : IsGood G A v) (ha : G.Adj v a) : ¬(a ∈ A ↔ v ∈ A) := by
  intro h
  exact (filter_eq_empty_iff.1 hg) ((mem_neighborFinset _ _ _).2 ha) h

lemma four_nbrs (hcub : G.IsRegularOfDegree 3) {x a b c d : V} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (ha : G.Adj x a) (hb : G.Adj x b)
    (hc : G.Adj x c) (hd : G.Adj x d) : False := by
  have hsub : ({a, b, c, d} : Finset V) ⊆ G.neighborFinset x := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simpa
  have hc := Finset.card_le_card hsub
  rw [G.card_neighborFinset_eq_degree, hcub x] at hc
  have h4 : ({a, b, c, d} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  omega

lemma twin_partner (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3)
    (hK : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) {v a b : V}
    (ha : IsTwin G v a) (hb : IsTwin G v b) : a = b := by
  by_contra hne
  exact no_three_twins G hconn hcub hK ha hb ⟨hne, ha.2.symm.trans hb.2⟩

lemma twin_unique (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3)
    (hK : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) {x y y' z z' : V}
    (hy : IsTwin G y y') (hz : IsTwin G z z') (ay : G.Adj x y) (az : G.Adj x z) :
    s(y, y') = s(z, z') := by
  by_cases h1 : y = z
  · subst h1
    have := twin_partner G hconn hcub hK hy hz
    subst this; rfl
  by_cases h2 : y = z'
  · subst h2
    have := twin_partner G hconn hcub hK hy (twin_symm G hz)
    subst this; exact Sym2.eq_swap
  by_cases h3 : y' = z
  · subst h3
    have := twin_partner G hconn hcub hK (twin_symm G hy) hz
    subst this; exact Sym2.eq_swap
  by_cases h4 : y' = z'
  · subst h4
    have := twin_partner G hconn hcub hK (twin_symm G hy) (twin_symm G hz)
    exact absurd this h1
  exact (twin_ports_disjoint G hcub hy hz h1 h2 h3 h4 ay (adj_twin G hy ay) az
    (adj_twin G hz az)).elim

lemma inDB_twin {y y' : V} (h : IsTwin G y y') (hs : ¬InDoubleBlock G y) :
    ¬InDoubleBlock G y' := by
  rintro ⟨y0, y0', a, b, hD, hx⟩
  refine hs ⟨y0, y0', a, b, hD, ?_⟩
  rcases hx with hx | hx
  · exact Or.inl (adj_twin G (twin_symm G h) hx)
  · exact Or.inr (adj_twin G (twin_symm G h) hx)

lemma port_not_twin {y y' x : V} (h : IsTwin G y y') (hs : ¬InDoubleBlock G y) (hx : G.Adj y x) :
    ¬IsTwinVertex G x := by
  rintro ⟨x', hx'⟩
  exact hs ⟨x, x', y, y', ⟨hx', h, hx.symm, adj_twin G h hx.symm⟩, Or.inl hx.symm⟩

lemma twin_good (hcub : G.IsRegularOfDegree 3) (hA : IsMaxCut G A) {y y' : V}
    (h : IsTwin G y y') : IsGood G A y :=
  (twins_good_same_side G hcub hA h.1 h.2).2.2.1

lemma t2_symm {u v : V} (h : IsType2Pair G A u v) : IsType2Pair G A v u :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.2.1, h.2.2.1, h.2.2.2.2.symm⟩

lemma mem_crossNbrs {u x : V} : x ∈ crossNbrs G A u ↔ G.Adj u x ∧ ¬(x ∈ A ↔ u ∈ A) := by
  simp [crossNbrs]

lemma t2_two (hcub : G.IsRegularOfDegree 3) (hA : IsMaxCut G A) (u : V) :
    ∃ a b, a ≠ b ∧ a ∈ crossNbrs G A u ∧ b ∈ crossNbrs G A u := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1
    (two_le_cross hcub (card_internal_le_one G hcub hA) u : 2 ≤ (crossNbrs G A u).card)
  exact ⟨a, b, hab, ha, hb⟩

lemma t2_cross_adj {u w x : V} (h : IsType2Pair G A u w) (hx : x ∈ crossNbrs G A u) :
    G.Adj u x ∧ G.Adj w x ∧ ¬(x ∈ A ↔ u ∈ A) := by
  have h' := (mem_crossNbrs G).1 hx
  have hx2 : x ∈ crossNbrs G A w := h.2.2.2.2 ▸ hx
  exact ⟨h'.1, ((mem_crossNbrs G).1 hx2).1, h'.2⟩

/-- A good vertex adjacent to twins is not itself... (used for twin ports being bad/good). -/
lemma sqgood_not_twin (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) (hA : IsMaxCut G A)
    {u w a : V} (h : IsType2Pair G A u w) (ha : a ∈ crossNbrs G A u) : ¬IsTwinVertex G a := by
  rintro ⟨a', ha'⟩
  have hua := (t2_cross_adj G h ha).1
  have hwa := (t2_cross_adj G h ha).2.1
  exact at_most_one_bad_port G hcub htf hA ha'.1 ha'.2 h.1 (G.adj_symm hua) (G.adj_symm hwa)
    h.2.2.1 h.2.2.2.1

lemma t2_cross_good (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) (hA : IsMaxCut G A)
    {u w x : V} (h : IsType2Pair G A u w) (hx : x ∈ crossNbrs G A u) : IsGood G A x := by
  obtain ⟨hua, hva, hca⟩ := t2_cross_adj G h hx
  exact type2_common_nbr_good G hcub htf hA h.1 h.2.2.1 h.2.2.2.1 h.2.1 hua hva hca

lemma t2_nbr_good (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) (hA : IsMaxCut G A)
    {u w x t : V} (h : IsType2Pair G A u w) (hx : x ∈ crossNbrs G A u) (hat : G.Adj x t)
    (htu : t ≠ u) (htw : t ≠ w) : IsGood G A t := by
  obtain ⟨hua, hva, hca⟩ := t2_cross_adj G h hx
  obtain ⟨a, b, hab, ha, hb⟩ := t2_two G hcub hA u
  obtain ⟨b', hb', hbx⟩ := Finset.exists_mem_ne
    (two_le_cross hcub (card_internal_le_one G hcub hA) u : 2 ≤ (crossNbrs G A u).card) x
  obtain ⟨hub, hvb, hcb⟩ := t2_cross_adj G h hb'
  exact square_third_nbr_good G hcub htf hA h.1 h.2.2.1 h.2.2.2.1 h.2.1 (Ne.symm hbx) hua hva
    hub hvb hca hcb hat htu htw

lemma t2_partner (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) (hA : IsMaxCut G A)
    {u w w' : V} (h1 : IsType2Pair G A u w) (h2 : IsType2Pair G A u w') : w = w' := by
  by_contra hne
  obtain ⟨a, b, hab, ha, hb⟩ := t2_two G hcub hA u
  obtain ⟨hua, hwa, -⟩ := t2_cross_adj G h1 ha
  obtain ⟨-, hwa', -⟩ := t2_cross_adj G h2 ha
  exact h2.2.2.2.1 (t2_nbr_good G hcub htf hA h1 ha hwa'.symm h2.1.symm (Ne.symm hne))

lemma t2_sym2_eq (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) (hA : IsMaxCut G A)
    {u w u2 w2 : V} (h1 : IsType2Pair G A u w) (h2 : IsType2Pair G A u2 w2)
    (h : u = u2 ∨ u = w2 ∨ w = u2 ∨ w = w2) : s(u, w) = s(u2, w2) := by
  rcases h with rfl | rfl | rfl | rfl
  · rw [t2_partner G hcub htf hA h1 h2]
  · have := t2_partner G hcub htf hA h1 (t2_symm G h2)
    rw [this]; exact Sym2.eq_swap
  · have := t2_partner G hcub htf hA (t2_symm G h1) h2
    rw [this]; exact Sym2.eq_swap
  · have := t2_partner G hcub htf hA (t2_symm G h1) (t2_symm G h2)
    rw [this]

lemma ne_of_good_bad {a b : V} (ha : IsGood G A a) (hb : ¬IsGood G A b) : a ≠ b :=
  fun e => hb (e ▸ ha)

lemma pair_mem_unique (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3)
    (hK : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) {y y' z z' b : V}
    (hy : IsTwin G y y') (hz : IsTwin G z z') (hb : b ∈ s(y, y')) (hb' : b ∈ s(z, z')) :
    s(y, y') = s(z, z') := by
  rcases Sym2.mem_iff.1 hb with h1 | h1 <;> rcases Sym2.mem_iff.1 hb' with h2 | h2
  · subst h1; subst h2; rw [twin_partner G hconn hcub hK hy hz]
  · subst h1; subst h2
    rw [twin_partner G hconn hcub hK hy (twin_symm G hz)]; exact Sym2.eq_swap
  · subst h1; subst h2
    rw [twin_partner G hconn hcub hK (twin_symm G hy) hz]; exact Sym2.eq_swap
  · subst h1; subst h2
    rw [twin_partner G hconn hcub hK (twin_symm G hy) (twin_symm G hz)]

lemma t2_bad {u w : V} (h : IsType2Pair G A u w) : ¬IsGood G A u := h.2.2.1

lemma sqgood_good (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) (hA : IsMaxCut G A)
    {x : V} (hx : IsSquareGood G A x) : IsGood G A x := by
  obtain ⟨u, w, h, hx⟩ := hx
  exact t2_cross_good G hcub htf hA h hx

lemma inPair_bad {x : V} (hx : InType2Pair G A x) : ¬IsGood G A x := by
  obtain ⟨y, h⟩ := hx
  exact h.2.2.1

lemma sq_rel_unique (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) (hA : IsMaxCut G A)
    {u w u2 w2 v : V} (h1 : IsType2Pair G A u w) (h2 : IsType2Pair G A u2 w2)
    (hv1 : v = u ∨ v = w ∨ v ∈ crossNbrs G A u) (hv2 : v = u2 ∨ v = w2 ∨ v ∈ crossNbrs G A u2) :
    s(u, w) = s(u2, w2) := by
  have bad1 : (v = u ∨ v = w) → ¬IsGood G A v := by
    rintro (rfl | rfl)
    · exact h1.2.2.1
    · exact h1.2.2.2.1
  have bad2 : (v = u2 ∨ v = w2) → ¬IsGood G A v := by
    rintro (rfl | rfl)
    · exact h2.2.2.1
    · exact h2.2.2.2.1
  by_cases hp1 : v = u ∨ v = w <;> by_cases hp2 : v = u2 ∨ v = w2
  · rcases hp1 with e1 | e1 <;> rcases hp2 with e2 | e2
    · exact t2_sym2_eq G hcub htf hA h1 h2 (Or.inl (e1.symm.trans e2))
    · exact t2_sym2_eq G hcub htf hA h1 h2 (Or.inr (Or.inl (e1.symm.trans e2)))
    · exact t2_sym2_eq G hcub htf hA h1 h2 (Or.inr (Or.inr (Or.inl (e1.symm.trans e2))))
    · exact t2_sym2_eq G hcub htf hA h1 h2 (Or.inr (Or.inr (Or.inr (e1.symm.trans e2))))
  · have hv2' : v ∈ crossNbrs G A u2 := by
      rcases hv2 with h | h | h
      · exact absurd (Or.inl h) hp2
      · exact absurd (Or.inr h) hp2
      · exact h
    exact absurd (t2_cross_good G hcub htf hA h2 hv2') (bad1 hp1)
  · have hv1' : v ∈ crossNbrs G A u := by
      rcases hv1 with h | h | h
      · exact absurd (Or.inl h) hp1
      · exact absurd (Or.inr h) hp1
      · exact h
    exact absurd (t2_cross_good G hcub htf hA h1 hv1') (bad2 hp2)
  · have hv1' : v ∈ crossNbrs G A u := by
      rcases hv1 with h | h | h
      · exact absurd (Or.inl h) hp1
      · exact absurd (Or.inr h) hp1
      · exact h
    have hv2' : v ∈ crossNbrs G A u2 := by
      rcases hv2 with h | h | h
      · exact absurd (Or.inl h) hp2
      · exact absurd (Or.inr h) hp2
      · exact h
    by_cases hi : u = u2 ∨ u = w2 ∨ w = u2 ∨ w = w2
    · exact t2_sym2_eq G hcub htf hA h1 h2 hi
    · push_neg at hi
      obtain ⟨n1, n2, n3, n4⟩ := hi
      obtain ⟨a1, a2, -⟩ := t2_cross_adj G h1 hv1'
      obtain ⟨b1, b2, -⟩ := t2_cross_adj G h2 hv2'
      exact (four_nbrs G hcub h1.1 n1 n2 n3 n4 h2.1 a1.symm a2.symm b1.symm b2.symm).elim

/-- Remaining edges: ends on one side, adjacent, not in a pair. -/
lemma edge_at {e : Sym2 V} {x : V} (he : e ∈ G.edgeFinset) (hx : x ∈ e) :
    ∃ z, e = s(x, z) ∧ G.Adj x z := by
  induction e using Sym2.ind with
  | h p q =>
    have hpq : G.Adj p q := by simpa using he
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact ⟨q, rfl, hpq⟩
    · exact ⟨p, Sym2.eq_swap, hpq.symm⟩

lemma term_other {e : Sym2 V} (he : e ∈ terminalEdges G A) {b z : V} (hb : e = s(b, z))
    (hnb : ¬InType2Pair G A b) : InType2Pair G A z ∧ (b ∈ A ↔ z ∈ A) := by
  obtain ⟨hside, ⟨x, hxe, hx⟩, -⟩ := (mem_filter.1 he).2
  subst hb
  rcases Sym2.mem_iff.1 hxe with rfl | rfl
  · exact absurd hx hnb
  · exact ⟨hx, hside b (Sym2.mem_mk_left _ _) x (Sym2.mem_mk_right _ _)⟩

lemma urem_not_mem {W : Finset V} {v : V} (hv : v ∈ Urem G A W) : v ∉ W := by
  obtain ⟨e, -, hv⟩ := mem_biUnion.1 hv
  exact (mem_filter.1 hv).2.1

lemma rem_side {e : Sym2 V} (he : e ∈ remEdges G A A ∪ remEdges G A Aᶜ) {x y : V}
    (hx : x ∈ e) (hy : y ∈ e) : (x ∈ A ↔ y ∈ A) := by
  rcases mem_union.1 he with h | h
  · exact iff_of_true ((mem_filter.1 h).2 x hx).1 ((mem_filter.1 h).2 y hy).1
  · have a := ((mem_filter.1 h).2 x hx).1
    have b := ((mem_filter.1 h).2 y hy).1
    rw [mem_compl] at a b
    exact iff_of_false a b

lemma rem_edge {e : Sym2 V} (he : e ∈ remEdges G A A ∪ remEdges G A Aᶜ) : e ∈ G.edgeFinset := by
  rcases mem_union.1 he with h | h <;> exact (mem_filter.1 h).1

lemma rem_not_pair {e : Sym2 V} (he : e ∈ remEdges G A A ∪ remEdges G A Aᶜ) {x : V} (hx : x ∈ e) :
    ¬InType2Pair G A x ∧ ¬IsBadPort G A x := by
  rcases mem_union.1 he with h | h <;> exact ((mem_filter.1 h).2 x hx).2

lemma remEnd_bad {x : V} (hx : IsRemEnd G A x) : ¬IsGood G A x := by
  obtain ⟨e, he, hx⟩ := hx
  obtain ⟨z, rfl, hxz⟩ := edge_at G (rem_edge G he) hx
  exact not_good_of_internal G hxz (rem_side G he (Sym2.mem_mk_right x z) hx)

lemma termEnd_bad (hcub : G.IsRegularOfDegree 3) {x : V} (hx : IsTerminalEnd G A x) :
    ¬IsGood G A x := by
  obtain ⟨-, y, hxy, hs, -⟩ := hx
  exact not_good_of_internal G hxy hs.symm

/-- Decomposition of membership in `Urem A ∪ Urem Aᶜ`. -/
lemma U_cases {v : V} (hv : v ∈ Urem G A A ∪ Urem G A Aᶜ) :
    ∃ W, (W = A ∨ W = Aᶜ) ∧ ∃ e ∈ remEdges G A W, v ∈ repairers G A W e := by
  rcases mem_union.1 hv with h | h
  · obtain ⟨e, he, hv⟩ := mem_biUnion.1 h
    exact ⟨A, Or.inl rfl, e, he, hv⟩
  · obtain ⟨e, he, hv⟩ := mem_biUnion.1 h
    exact ⟨Aᶜ, Or.inr rfl, e, he, hv⟩

lemma U_good {v : V} (hv : v ∈ Urem G A A ∪ Urem G A Aᶜ) : IsGood G A v := by
  obtain ⟨W, -, e, -, hv⟩ := U_cases G hv
  exact (mem_filter.1 hv).2.2.1

/-- A repairer of a remaining edge has a neighbour that is bad and not in a type-2 pair. -/
lemma U_nbr {v : V} (hv : v ∈ Urem G A A ∪ Urem G A Aᶜ) :
    ∃ x, G.Adj v x ∧ ¬IsGood G A x ∧ ¬InType2Pair G A x := by
  obtain ⟨W, hW, e, he, hv⟩ := U_cases G hv
  obtain ⟨-, -, -, x, hxe, hvx⟩ := mem_filter.1 hv
  have hU : e ∈ remEdges G A A ∪ remEdges G A Aᶜ := by
    rcases hW with rfl | rfl
    · exact mem_union_left _ he
    · exact mem_union_right _ he
  obtain ⟨z, rfl, hxz⟩ := edge_at G (rem_edge G hU) hxe
  exact ⟨x, hvx, not_good_of_internal G hxz (rem_side G hU (Sym2.mem_mk_right x z) hxe),
    (rem_not_pair G hU hxe).1⟩

lemma U_not_twin (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) (hA : IsMaxCut G A)
    {v : V} (hv : v ∈ Urem G A A ∪ Urem G A Aᶜ) : ¬IsTwinVertex G v := by
  obtain ⟨W, hW, e, he, hv⟩ := U_cases G hv
  exact repairers_not_twin G hcub htf hA W hW e he v hv

end Helpers

section Counting

variable (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V}

/-- All single-block twin pairs. -/
noncomputable def allSingle : Finset (Sym2 V) :=
  univ.filter fun p => ∃ y y', p = s(y, y') ∧ IsTwin G y y' ∧ ¬InDoubleBlock G y

lemma count_single (hcub : G.IsRegularOfDegree 3) (hA : IsMaxCut G A) :
    (singlePairs G A).card + (singlePairs G Aᶜ).card ≤ (allSingle G).card := by
  have hd : Disjoint (singlePairs G A) (singlePairs G Aᶜ) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨y, y', rfl, h, hs, hy⟩ := (mem_filter.1 hp).2
    obtain ⟨z, z', hz, h', hs', hz'⟩ := (mem_filter.1 hq).2
    have hside := (twins_good_same_side G hcub hA h.1 h.2).1
    rw [mem_compl, not_not] at hz'
    rcases Sym2.eq_iff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hy (h1 ▸ hz')
    · exact hy (hside.2 (h2 ▸ hz'))
  rw [← card_union_of_disjoint hd]
  refine card_le_card fun p hp => ?_
  rcases mem_union.1 hp with h | h <;>
    · obtain ⟨y, y', rfl, h1, h2, -⟩ := (mem_filter.1 h).2
      exact mem_filter.2 ⟨mem_univ _, y, y', rfl, h1, h2⟩

lemma count_twin (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3)
    (hK : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) :
    (allSingle G).card * 2 ≤ (univ.filter (IsSingleTwin G)).card := by
  refine dc (allSingle G) (univ.filter (IsSingleTwin G)) (fun p v => v ∈ p) 2 ?_ ?_
  · intro p hp
    obtain ⟨y, y', rfl, h, hs⟩ := (mem_filter.1 hp).2
    refine ⟨{y, y'}, by rw [card_pair h.1], fun b hb => ?_⟩
    rw [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact ⟨mem_filter.2 ⟨mem_univ _, ⟨y', h⟩, hs⟩, Sym2.mem_mk_left _ _⟩
    · exact ⟨mem_filter.2 ⟨mem_univ _, ⟨y, twin_symm G h⟩, inDB_twin G h hs⟩,
        Sym2.mem_mk_right _ _⟩
  · intro b hb p hp q hq hbp hbq
    obtain ⟨y, y', rfl, h, -⟩ := (mem_filter.1 hp).2
    obtain ⟨z, z', rfl, h', -⟩ := (mem_filter.1 hq).2
    exact pair_mem_unique G hconn hcub hK h h' hbp hbq

lemma count_base (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3)
    (hK : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) (hA : IsMaxCut G A) :
    (allSingle G).card * 2 ≤ (univ.filter (IsBasePort G A)).card := by
  refine dc (allSingle G) (univ.filter (IsBasePort G A))
    (fun p x => ∃ y y', p = s(y, y') ∧ IsTwin G y y' ∧ ¬InDoubleBlock G y ∧ G.Adj y x ∧
      IsGood G A x ∧ ¬((∀ z ∈ G.neighborFinset y, IsGood G A z) ∧
        (G.neighborFinset y).toList.head? = some x)) 2 ?_ ?_
  · intro p hp
    obtain ⟨y, y', rfl, h, hs⟩ := (mem_filter.1 hp).2
    set S := (G.neighborFinset y).filter fun x => IsGood G A x ∧
      ¬((∀ z ∈ G.neighborFinset y, IsGood G A z) ∧ (G.neighborFinset y).toList.head? = some x)
      with hSdef
    have hw : ∃ w, ∀ x ∈ G.neighborFinset y, x ≠ w → x ∈ S := by
      by_cases hall : ∀ z ∈ G.neighborFinset y, IsGood G A z
      · refine ⟨((G.neighborFinset y).toList.head?).getD y, fun x hx hne => ?_⟩
        refine mem_filter.2 ⟨hx, hall x hx, ?_⟩
        rintro ⟨-, hh⟩
        apply hne
        rw [hh]; rfl
      · push_neg at hall
        obtain ⟨z, hz, hbz⟩ := hall
        refine ⟨z, fun x hx hne => mem_filter.2 ⟨hx, ?_, fun h' => hbz (h'.1 z hz)⟩⟩
        by_contra hb
        exact at_most_one_bad_port G hcub htf hA h.1 h.2 hne ((mem_neighborFinset _ _ _).1 hx)
          ((mem_neighborFinset _ _ _).1 hz) hb hbz
    obtain ⟨w, hw⟩ := hw
    refine ⟨S, ?_, fun b hb => ?_⟩
    · have h3 : (G.neighborFinset y).card = 3 := by
        rw [card_neighborFinset_eq_degree, hcub y]
      have h4 : (G.neighborFinset y).erase w ⊆ S := fun x hx => hw x (mem_of_mem_erase hx)
        (ne_of_mem_erase hx)
      have h5 := card_le_card h4
      have h6 := pred_card_le_card_erase (s := G.neighborFinset y) (a := w)
      omega
    · obtain ⟨hbN, hg, hn⟩ := mem_filter.1 hb
      have hadj := (mem_neighborFinset _ _ _).1 hbN
      exact ⟨mem_filter.2 ⟨mem_univ _, y, y', h, hs, hadj, hg, hn⟩, y, y', rfl, h, hs, hadj,
        hg, hn⟩
  · intro x hx p hp q hq hpx hqx
    obtain ⟨y, y', rfl, h, hs, hyx, -⟩ := hpx
    obtain ⟨z, z', rfl, h', hs', hzx, -⟩ := hqx
    exact twin_unique G hconn hcub hK h h' hyx.symm hzx.symm

lemma count_sq (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) (hA : IsMaxCut G A) :
    (pairs G A).card * 4 ≤ (univ.filter (IsSquareVertex G A)).card := by
  refine dc (pairs G A) (univ.filter (IsSquareVertex G A))
    (fun p v => ∃ u w, p = s(u, w) ∧ IsType2Pair G A u w ∧
      (v = u ∨ v = w ∨ v ∈ crossNbrs G A u)) 4 ?_ ?_
  · intro p hp
    obtain ⟨u, w, rfl, h⟩ := (mem_filter.1 hp).2
    have hd : Disjoint ({u, w} : Finset V) (crossNbrs G A u) := by
      rw [Finset.disjoint_left]
      intro x hx hxc
      have := ((mem_crossNbrs G).1 hxc).2
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact this Iff.rfl
      · exact this h.2.1.symm
    refine ⟨{u, w} ∪ crossNbrs G A u, ?_, fun b hb => ?_⟩
    · rw [card_union_of_disjoint hd, card_pair h.1]
      have := two_le_cross hcub (card_internal_le_one G hcub hA) u
      have h2 : 2 ≤ (crossNbrs G A u).card := this
      omega
    · rw [mem_union, mem_insert, mem_singleton] at hb
      rcases hb with (h0 | h0) | hb
      · subst h0
        exact ⟨mem_filter.2 ⟨mem_univ _, Or.inl ⟨w, h⟩⟩, b, w, rfl, h, Or.inl rfl⟩
      · subst h0
        exact ⟨mem_filter.2 ⟨mem_univ _, Or.inl ⟨u, t2_symm G h⟩⟩, u, b, rfl, h,
          Or.inr (Or.inl rfl)⟩
      · exact ⟨mem_filter.2 ⟨mem_univ _, Or.inr ⟨u, w, h, hb⟩⟩, u, w, rfl, h,
          Or.inr (Or.inr hb)⟩
  · intro v hv p hp q hq hp' hq'
    obtain ⟨u, w, rfl, h1, hv1⟩ := hp'
    obtain ⟨u2, w2, rfl, h2, hv2⟩ := hq'
    exact sq_rel_unique G hcub htf hA h1 h2 hv1 hv2

lemma count_term (hcub : G.IsRegularOfDegree 3) (hA : IsMaxCut G A) :
    (terminalEdges G A).card ≤ (univ.filter (IsTerminalEnd G A)).card := by
  have key := dc (terminalEdges G A) (univ.filter (IsTerminalEnd G A))
    (fun e y => y ∈ e ∧ ¬InType2Pair G A y) 1 ?_ ?_
  · simpa using key
  · intro e he
    have hed := (mem_filter.1 he).1
    obtain ⟨-, -, y, hye, hy⟩ := (mem_filter.1 he).2
    obtain ⟨z, hez, hyz⟩ := edge_at G hed hye
    obtain ⟨hz, hs⟩ := term_other G he hez hy
    refine ⟨{y}, by simp, fun b hb => ?_⟩
    rw [mem_singleton] at hb
    subst hb
    exact ⟨mem_filter.2 ⟨mem_univ _, hy, z, hyz, hs, hz⟩, hye, hy⟩
  · intro y hy e he e' he' h1 h2
    have hed := (mem_filter.1 he).1
    have hed' := (mem_filter.1 he').1
    obtain ⟨z, hez, hyz⟩ := edge_at G hed h1.1
    obtain ⟨z', hez', hyz'⟩ := edge_at G hed' h2.1
    obtain ⟨-, hs⟩ := term_other G he hez h1.2
    obtain ⟨-, hs'⟩ := term_other G he' hez' h2.2
    have := internal_unique G hcub hA hyz hyz' hs.symm hs'.symm
    rw [hez, hez', this]

lemma count_rem (hcub : G.IsRegularOfDegree 3) (hA : IsMaxCut G A) :
    (remEdges G A A).card + (remEdges G A Aᶜ).card ≤ (remEdges G A A ∪ remEdges G A Aᶜ).card := by
  have hd : Disjoint (remEdges G A A) (remEdges G A Aᶜ) := by
    rw [Finset.disjoint_left]
    intro e ha hb
    induction e using Sym2.ind with
    | h p q =>
      exact absurd ((mem_filter.1 ha).2 p (Sym2.mem_mk_left p q)).1
        (mem_compl.1 ((mem_filter.1 hb).2 p (Sym2.mem_mk_left p q)).1 |> fun h => h)
  exact (card_union_of_disjoint hd).symm.le

lemma count_remEnd (hcub : G.IsRegularOfDegree 3) (hA : IsMaxCut G A) :
    (remEdges G A A ∪ remEdges G A Aᶜ).card * 2 ≤ (univ.filter (IsRemEnd G A)).card := by
  refine dc _ (univ.filter (IsRemEnd G A)) (fun e x => x ∈ e) 2 ?_ ?_
  · intro e he
    have hed := rem_edge G he
    induction e using Sym2.ind with
    | h p q =>
      have hpq : G.Adj p q := by simpa using hed
      refine ⟨{p, q}, by rw [card_pair hpq.ne], fun b hb => ?_⟩
      rw [mem_insert, mem_singleton] at hb
      have hb' : b ∈ s(p, q) := by
        rcases hb with rfl | rfl
        · exact Sym2.mem_mk_left _ _
        · exact Sym2.mem_mk_right _ _
      exact ⟨mem_filter.2 ⟨mem_univ _, s(p, q), he, hb'⟩, hb'⟩
  · intro x hx e he e' he' h1 h2
    obtain ⟨z, hez, hxz⟩ := edge_at G (rem_edge G he) h1
    obtain ⟨z', hez', hxz'⟩ := edge_at G (rem_edge G he') h2
    have s1 : z ∈ A ↔ x ∈ A := by
      rw [hez] at he
      exact rem_side G he (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
    have s2 : z' ∈ A ↔ x ∈ A := by
      rw [hez'] at he'
      exact rem_side G he' (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
    rw [hez, hez', internal_unique G hcub hA hxz hxz' s1 s2]

lemma count_U : (Urem G A A).card + (Urem G A Aᶜ).card = (Urem G A A ∪ Urem G A Aᶜ).card := by
  have hd : Disjoint (Urem G A A) (Urem G A Aᶜ) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    exact urem_not_mem G h2 (mem_compl.2 (urem_not_mem G h1))
  exact (card_union_of_disjoint hd).symm

end Counting

section Pointwise

variable (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V}

/-- The pointwise charge. -/
noncomputable def charge (A : Finset V) (v : V) : ℕ :=
  2 * (if IsSquareVertex G A v then 1 else 0) + 2 * (if IsTerminalEnd G A v then 1 else 0) +
    2 * (if IsRemEnd G A v then 1 else 0) + 2 * (if IsSingleTwin G v then 1 else 0) +
    (if IsBasePort G A v then 1 else 0) + (if v ∈ Urem G A A ∪ Urem G A Aᶜ then 1 else 0)

lemma charge_le_aux (Sq TE RE ST BP U Good : Prop) [Decidable Sq] [Decidable TE] [Decidable RE]
    [Decidable ST] [Decidable BP] [Decidable U] [Decidable Good]
    (h1 : Sq → ¬TE) (h2 : Sq → ¬RE) (h3 : Sq → ¬ST) (h4 : TE → ¬RE) (h5 : TE → ¬ST)
    (h6 : RE → ¬ST) (h7 : Sq → ¬BP) (h8 : TE → ¬BP) (h9 : RE → ¬BP) (h10 : ST → ¬BP)
    (h11 : Sq → ¬U) (h12 : TE → ¬U) (h13 : RE → ¬U) (h14 : ST → ¬U) (h15 : U → Good) :
    2 * (if Sq then 1 else 0) + 2 * (if TE then 1 else 0) + 2 * (if RE then 1 else 0) +
      2 * (if ST then 1 else 0) + (if BP then 1 else 0) + (if U then 1 else 0) ≤
    (if Sq ∨ TE ∨ RE ∨ ST then 2 else if BP then 1 + (if U then 1 else 0)
      else if Good ∧ U then 1 else 0) := by
  by_cases a : Sq <;> by_cases b : TE <;> by_cases c : RE <;> by_cases d : ST <;>
    by_cases e : BP <;> by_cases f : U <;> by_cases g : Good <;> simp_all

lemma charge_le (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3)
    (hK : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) (hA : IsMaxCut G A) (v : V) :
    charge G A v ≤ alloc G A v := by
  unfold charge alloc
  have hgoodU : ∀ {x : V}, IsSquareGood G A x → IsGood G A x := fun hx =>
    sqgood_good G hcub htf hA hx
  have badSq : ∀ {x : V}, IsSquareVertex G A x → InType2Pair G A x ∨ IsSquareGood G A x := id
  refine charge_le_aux _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- Sq → ¬TE
    rintro (hp | hg) ht
    · exact ht.1 hp
    · exact termEnd_bad G hcub ht (hgoodU hg)
  · -- Sq → ¬RE
    rintro (hp | hg) ⟨e, he, hx⟩
    · exact (rem_not_pair G he hx).1 hp
    · exact remEnd_bad G ⟨e, he, hx⟩ (hgoodU hg)
  · -- Sq → ¬ST
    rintro (hp | ⟨u, w, h, hx⟩) hst
    · obtain ⟨⟨z, hz⟩, -⟩ := hst
      exact inPair_bad G hp (twin_good G hcub hA hz)
    · exact sqgood_not_twin G hcub htf hA h hx hst.1
  · -- TE → ¬RE
    rintro ⟨-, y, hxy, hs, hy⟩ ⟨e, he, hx⟩
    obtain ⟨z, rfl, hxz⟩ := edge_at G (rem_edge G he) hx
    have := internal_unique G hcub hA hxy hxz hs.symm
      (rem_side G he (Sym2.mem_mk_right _ _) hx)
    exact (rem_not_pair G he (Sym2.mem_mk_right _ _)).1 (this ▸ hy)
  · -- TE → ¬ST
    rintro ht ⟨⟨z, hz⟩, -⟩
    exact termEnd_bad G hcub ht (twin_good G hcub hA hz)
  · -- RE → ¬ST
    rintro hr ⟨⟨z, hz⟩, -⟩
    exact remEnd_bad G hr (twin_good G hcub hA hz)
  · -- Sq → ¬BP
    rintro (hp | ⟨u, w, h, hx⟩) ⟨y, y', hy, -, hyx, hgx, -⟩
    · exact inPair_bad G hp hgx
    · obtain ⟨hua, hwa, -⟩ := t2_cross_adj G h hx
      refine four_nbrs G hcub (x := _) (a := y) (b := y') (c := u) (d := w) hy.1
        (ne_of_good_bad G (twin_good G hcub hA hy) h.2.2.1)
        (ne_of_good_bad G (twin_good G hcub hA hy) h.2.2.2.1)
        (ne_of_good_bad G (twin_good G hcub hA (twin_symm G hy)) h.2.2.1)
        (ne_of_good_bad G (twin_good G hcub hA (twin_symm G hy)) h.2.2.2.1) h.1
        hyx.symm (adj_twin G hy hyx.symm) hua.symm hwa.symm
  · -- TE → ¬BP
    rintro ht ⟨y, y', -, -, -, hgx, -⟩
    exact termEnd_bad G hcub ht hgx
  · -- RE → ¬BP
    rintro hr ⟨y, y', -, -, -, hgx, -⟩
    exact remEnd_bad G hr hgx
  · -- ST → ¬BP
    rintro hst ⟨y, y', hy, hs, hyx, -⟩
    exact port_not_twin G hy hs hyx hst.1
  · -- Sq → ¬U
    rintro (hp | ⟨u, w, h, hx⟩) hU
    · exact inPair_bad G hp (U_good G hU)
    · obtain ⟨x, hvx, hxb, hxp⟩ := U_nbr G hU
      by_cases hxu : x = u
      · exact hxp (hxu ▸ ⟨w, h⟩)
      by_cases hxw : x = w
      · exact hxp (hxw ▸ ⟨u, t2_symm G h⟩)
      exact hxb (t2_nbr_good G hcub htf hA h hx hvx hxu hxw)
  · -- TE → ¬U
    rintro ht hU
    exact termEnd_bad G hcub ht (U_good G hU)
  · -- RE → ¬U
    rintro hr hU
    exact remEnd_bad G hr (U_good G hU)
  · -- ST → ¬U
    rintro hst hU
    exact U_not_twin G hcub htf hA hU hst.1
  · exact fun hU => U_good G hU

end Pointwise

section L12

variable (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V}

lemma exists_good (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3)
    (hA : IsMaxCut G A) : ∃ g, IsGood G A g := by
  obtain ⟨v⟩ := hconn.nonempty
  by_cases hv : IsGood G A v
  · exact ⟨v, hv⟩
  · obtain ⟨v', hv'⟩ := nonempty_iff_ne_empty.2 hv
    obtain ⟨hmem, hside⟩ := mem_filter.1 hv'
    obtain ⟨u, -, -, hu⟩ := bad_has_good_cross_neighbour G hcub htf hA v v'
      ((mem_neighborFinset _ _ _).1 hmem) hside
    exact ⟨u, hu⟩

lemma alloc_two {v : V} (h : 2 ≤ alloc G A v) :
    (IsSquareVertex G A v ∨ IsTerminalEnd G A v ∨ IsRemEnd G A v ∨ IsSingleTwin G v) ∨
      (IsBasePort G A v ∧ v ∈ Urem G A A ∪ Urem G A Aᶜ) := by
  unfold alloc at h
  by_cases h1 : IsSquareVertex G A v ∨ IsTerminalEnd G A v ∨ IsRemEnd G A v ∨ IsSingleTwin G v
  · exact Or.inl h1
  · rw [if_neg h1] at h
    by_cases h2 : IsBasePort G A v
    · rw [if_pos h2] at h
      refine Or.inr ⟨h2, ?_⟩
      by_contra h3
      rw [if_neg h3] at h
      omega
    · rw [if_neg h2] at h
      split_ifs at h <;> omega

/-- If `α ≥ 2` everywhere there is no type-2 pair. -/
lemma no_pair (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) (hA : IsMaxCut G A)
    (hall : ∀ v, 2 ≤ alloc G A v) (u w : V) : ¬IsType2Pair G A u w := by
  intro h
  obtain ⟨a, b, hab, ha, hb⟩ := t2_two G hcub hA u
  obtain ⟨hua, hwa, hca⟩ := t2_cross_adj G h ha
  obtain ⟨hub, hvb, hcb⟩ := t2_cross_adj G h hb
  obtain ⟨t, ht⟩ : (G.neighborFinset a \ {u, w}).Nonempty := by
    have := le_card_sdiff {u, w} (G.neighborFinset a)
    rw [card_neighborFinset_eq_degree, hcub a, card_pair h.1] at this
    exact card_pos.1 (by omega)
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or, mem_neighborFinset] at ht
  obtain ⟨hat, htu, htw⟩ := ht
  have tgood := t2_nbr_good G hcub htf hA h ha hat htu htw
  have hagood := t2_cross_good G hcub htf hA h ha
  rcases alloc_two G (hall t) with (hsq | hte | hre | hst) | ⟨hbp, hU⟩
  · rcases hsq with hp | ⟨u2, v2, h2, ht2⟩
    · exact inPair_bad G hp tgood
    · obtain ⟨hu2t, hv2t, hc3⟩ := t2_cross_adj G h2 ht2
      exact square_third_nbr_not_square_good G hcub htf hA h.1 h.2.2.1 h.2.2.2.1 h.2.1 hab hua
        hwa hub hvb hca hcb hat htu htw h2.1 hu2t.symm hv2t.symm h2.2.2.1 h2.2.2.2.1
        (fun e => hc3 e.symm) (fun e => hc3 (e.symm.trans h2.2.1.symm))
  · exact termEnd_bad G hcub hte tgood
  · exact remEnd_bad G hre tgood
  · obtain ⟨⟨t', ht'⟩, -⟩ := hst
    exact four_nbrs G hcub (x := a) (a := u) (b := w) (c := t) (d := t') h.1 (Ne.symm htu)
      (ne_of_good_bad G (twin_good G hcub hA (twin_symm G ht')) h.2.2.1).symm (Ne.symm htw)
      (ne_of_good_bad G (twin_good G hcub hA (twin_symm G ht')) h.2.2.2.1).symm ht'.1
      hua.symm hwa.symm hat (adj_twin G ht' hat)
  · obtain ⟨y, y', hy, hs, hyt, -⟩ := hbp
    obtain ⟨x, htx, hxb, hxp⟩ := U_nbr G hU
    have hnt := sqgood_not_twin G hcub htf hA h ha
    exact four_nbrs G hcub (x := t) (a := a) (b := x) (c := y) (d := y')
      (ne_of_good_bad G hagood hxb)
      (fun e => hnt (e ▸ ⟨y', hy⟩)) (fun e => hnt (e ▸ ⟨y, twin_symm G hy⟩))
      (ne_of_good_bad G (twin_good G hcub hA hy) hxb).symm
      (ne_of_good_bad G (twin_good G hcub hA (twin_symm G hy)) hxb).symm hy.1
      hat.symm htx hyt.symm (adj_twin G hy hyt.symm)

end L12

section Main

variable (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V} (hconn : G.Connected)
  (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3)
  (hK : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) (hA : IsMaxCut G A)

include hconn hK in
/-- **L11b (budget)**: `6 · extra ≤ ∑ α`. -/
theorem budget :
    6 * ((RW G hcub htf hA A).card + (RW G hcub htf hA Aᶜ).card) ≤ ∑ v, alloc G A v := by
  have hT := Classical.choose_spec (twin_choice G hcub htf hA)
  have hP := (Classical.choose_spec (peeling G hcub htf hA)).2
  have hI : ∀ W, 6 * (item3 G (A := A) W).card ≤ 4 * (remEdges G A W).card + (Urem G A W).card :=
    fun W => (Classical.choose_spec (hitting (remEdges G A W) (repairers G A W))).2.2
  have hR : ∀ W, (RW G hcub htf hA W).card ≤
      (Classical.choose (twin_choice G hcub htf hA) W).card +
      (Classical.choose (peeling G hcub htf hA) W).card + (item3 G (A := A) W).card := by
    intro W
    unfold RW
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hTA := (hT A (Or.inl rfl)).2.2.2
  have hTB := (hT Aᶜ (Or.inr rfl)).2.2.2
  have c1 := count_single G hcub hA
  have c2 := count_twin G hconn hcub hK
  have c3 := count_base G hconn hcub htf hK hA
  have c4 := count_sq G hcub htf hA
  have c5 := count_term G hcub hA
  have c6 := count_rem G hcub hA
  have c7 := count_remEnd G hcub hA
  have c8 := count_U G (A := A)
  have hsum : ∑ v, charge G A v =
      2 * (univ.filter (IsSquareVertex G A)).card + 2 * (univ.filter (IsTerminalEnd G A)).card +
      2 * (univ.filter (IsRemEnd G A)).card + 2 * (univ.filter (IsSingleTwin G)).card +
      (univ.filter (IsBasePort G A)).card + (Urem G A A ∪ Urem G A Aᶜ).card := by
    have hU : (univ.filter fun v => v ∈ Urem G A A ∪ Urem G A Aᶜ) = Urem G A A ∪ Urem G A Aᶜ := by
      ext; simp
    unfold charge
    simp only [sum_add_distrib, ← mul_sum, ← card_filter, hU]
  have hIA := hI A
  have hIB := hI Aᶜ
  have hRA := hR A
  have hRB := hR Aᶜ
  have hle : ∑ v, charge G A v ≤ ∑ v, alloc G A v :=
    sum_le_sum fun v _ => charge_le G hconn hcub htf hK hA v
  omega

include hconn hcub htf hK hA in
/-- **L12 (strict slack)**: some vertex has `α ≤ 1`. -/
theorem exists_alloc_le_one : ∃ v, alloc G A v ≤ 1 := by
  by_contra hcon
  have hall : ∀ v, 2 ≤ alloc G A v := fun v => by
    by_contra h; exact hcon ⟨v, by omega⟩
  have hnp := no_pair G hcub htf hA hall
  obtain ⟨g, hg⟩ := exists_good G hconn hcub htf hA
  obtain ⟨y, y', hy, hs⟩ : ∃ y y', IsTwin G y y' ∧ ¬InDoubleBlock G y := by
    rcases alloc_two G (hall g) with (hsq | hte | hre | hst) | ⟨⟨y, y', hy, hs, -⟩, -⟩
    · exfalso
      rcases hsq with ⟨z, hz⟩ | ⟨u, w, h, -⟩
      · exact hnp _ _ hz
      · exact hnp _ _ h
    · exfalso
      obtain ⟨-, z, -, -, ⟨z', hz'⟩⟩ := hte
      exact hnp _ _ hz'
    · exact absurd hg (remEnd_bad G hre)
    · obtain ⟨⟨y', hy⟩, hs⟩ := hst
      exact ⟨g, y', hy, hs⟩
    · exact ⟨y, y', hy, hs⟩
  have hports : ∀ p, G.Adj y p → IsGood G A p := by
    intro p hp
    by_contra hb
    rcases alloc_two G (hall p) with (hsq | hte | hre | hst) | ⟨⟨y0, y0', -, -, -, hgd, -⟩, -⟩
    · rcases hsq with ⟨z, hz⟩ | ⟨u, w, h, -⟩
      · exact hnp _ _ hz
      · exact hnp _ _ h
    · obtain ⟨-, z, -, -, ⟨z', hz'⟩⟩ := hte
      exact hnp _ _ hz'
    · obtain ⟨e, he, hpe⟩ := hre
      exact (rem_not_pair G he hpe).2 ⟨⟨y, y', hy, hp⟩, hb⟩
    · obtain ⟨⟨z, hz⟩, -⟩ := hst
      exact hb (twin_good G hcub hA hz)
    · exact hb hgd
  have hne : (G.neighborFinset y).toList ≠ [] := by
    rw [Ne, Finset.toList_eq_nil]
    intro h0
    have := card_neighborFinset_eq_degree G y
    rw [hcub y, h0] at this
    simp at this
  obtain ⟨h, tl, hl⟩ := List.exists_cons_of_ne_nil hne
  have hhead : (G.neighborFinset y).toList.head? = some h := by rw [hl]; rfl
  have hhN : h ∈ G.neighborFinset y := by
    rw [← Finset.mem_toList, hl]; exact List.mem_cons_self
  have hyh : G.Adj y h := (mem_neighborFinset _ _ _).1 hhN
  rcases alloc_two G (hall h) with (hsq | hte | hre | hst) | ⟨⟨y0, y0', hy0, hs0, hy0h, hgd, hnot⟩, -⟩
  · rcases hsq with ⟨z, hz⟩ | ⟨u, w, h', -⟩
    · exact hnp _ _ hz
    · exact hnp _ _ h'
  · obtain ⟨-, z, -, -, ⟨z', hz'⟩⟩ := hte
    exact hnp _ _ hz'
  · exact remEnd_bad G hre (hports h hyh)
  · exact port_not_twin G hy hs hyh hst.1
  · have hpair := twin_unique G hconn hcub hK hy0 hy hy0h.symm hyh.symm
    have hmem : y0 ∈ s(y, y') := hpair ▸ Sym2.mem_mk_left y0 y0'
    have hN : G.neighborFinset y0 = G.neighborFinset y := by
      rcases Sym2.mem_iff.1 hmem with rfl | rfl
      · rfl
      · exact hy.2.symm
    apply hnot
    rw [hN]
    exact ⟨fun z hz => hports z ((mem_neighborFinset _ _ _).1 hz), hhead⟩

end Main

end IdentifyingCodeEquality.Budget

#print axioms IdentifyingCodeEquality.Budget.budget
#print axioms IdentifyingCodeEquality.Budget.exists_alloc_le_one
