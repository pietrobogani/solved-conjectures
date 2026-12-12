import ICE.Assembly

/-! Module `ICE.CodesIdentifying` (S2, Lean specialist): `codes_identifying` (L11a), drafted against
the **strengthened** `double_labels` spec taken as explicit hypotheses (`codes_identifying_aux`).
Stage 1: `K_W = W ∪ R_W ∪ c W` is a code (`stage1`, from the abstract `K_code`).
Stage 2: remove `b W` one block at a time (`remove_all`, `blockOK_of_labels`). -/

namespace IdentifyingCodeEquality

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

section Stage1

open scoped Classical

variable {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V}

/-- Side `W` of a max cut has at most one same-side neighbour per vertex. -/
lemma side_hyp (hcub : G.IsRegularOfDegree 3) (hA : IsMaxCut G A) {W : Finset V}
    (hW : W = A ∨ W = Aᶜ) :
    ∀ v, ((G.neighborFinset v).filter fun y => y ∈ W ↔ v ∈ W).card ≤ 1 := by
  rcases hW with rfl | rfl
  · exact card_internal_le_one G hcub hA
  · intro v
    refine le_trans (le_of_eq (congrArg card (filter_congr fun y _ => ?_)))
      (card_internal_le_one G hcub hA v)
    simp only [mem_compl]; exact not_iff_not

lemma side_iff {W : Finset V} (hW : W = A ∨ W = Aᶜ) (x z : V) :
    (x ∈ W ↔ z ∈ W) ↔ (x ∈ A ↔ z ∈ A) := by
  rcases hW with rfl | rfl
  · exact Iff.rfl
  · simp only [mem_compl]; exact not_iff_not

/-- Two ends of an internal edge of `W` are separated by a vertex `z ∈ K \ W` adjacent to an end. -/
lemma edge_sep (htf : G.CliqueFree 3) {W K : Finset V} {u v : V} (hu : u ∈ W) (hv : v ∈ W)
    (huv : G.Adj u v) (h : closedNbhd G u ∩ K = closedNbhd G v ∩ K) {x z : V}
    (hx : x ∈ s(u, v)) (hz : z ∈ K) (hzW : z ∉ W) (hxz : G.Adj x z) : False := by
  have hzu : z ≠ u := fun e => hzW (e ▸ hu)
  have hzv : z ≠ v := fun e => hzW (e ▸ hv)
  rcases Sym2.mem_iff.1 hx with rfl | rfl
  · have : z ∈ closedNbhd G v ∩ K := h ▸ mem_inter.2 ⟨closedNbhd_mem.2 (Or.inr hxz), hz⟩
    rcases closedNbhd_mem.1 (mem_inter.1 this).1 with e | e
    · exact hzv e
    · exact not_triangle htf huv hxz e
  · have : z ∈ closedNbhd G u ∩ K := h.symm ▸ mem_inter.2 ⟨closedNbhd_mem.2 (Or.inr hxz), hz⟩
    rcases closedNbhd_mem.1 (mem_inter.1 this).1 with e | e
    · exact hzu e
    · exact not_triangle htf huv e hxz

/-- Stage 1, case (i): no collision between adjacent vertices of `W`. -/
theorem edge_case (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) (hA : IsMaxCut G A)
    {W : Finset V} (hW : W = A ∨ W = Aᶜ) {K : Finset V}
    (hTw : ∀ y y', IsTwin G y y' → y ∉ W → y ∈ K ∨ y' ∈ K)
    (hPE : ∀ e ∈ pairEdges G A W, ∃ x ∈ e, ∃ z ∈ K, z ∉ W ∧ G.Adj x z)
    (hRem : ∀ e ∈ remEdges G A W, ∃ x ∈ e, ∃ z ∈ K, z ∉ W ∧ G.Adj x z)
    {u v : V} (hu : u ∈ W) (hv : v ∈ W) (huv : G.Adj u v)
    (h : closedNbhd G u ∩ K = closedNbhd G v ∩ K) : False := by
  have hmemE : s(u, v) ∈ G.edgeFinset := by simpa using huv
  have hW' : ∀ x ∈ s(u, v), x ∈ W := fun x hx => by
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> assumption
  suffices ∃ x ∈ s(u, v), ∃ z ∈ K, z ∉ W ∧ G.Adj x z by
    obtain ⟨x, hx, z, hz, hzW, hxz⟩ := this
    exact edge_sep htf hu hv huv h hx hz hzW hxz
  by_cases h1 : ∃ x ∈ s(u, v), InType2Pair G A x
  · exact hPE _ (mem_filter.2 ⟨hmemE, hW', h1⟩)
  by_cases h2 : ∃ x ∈ s(u, v), IsBadPort G A x
  · obtain ⟨x, hx, ⟨y, y', hyy', hyx⟩, -⟩ := h2
    have hxW := hW' x hx
    obtain ⟨hs, hc, -, -⟩ := twins_good_same_side G hcub hA hyy'.1 hyy'.2
    have hyW : y ∉ W := fun hy => hc x hyx ((side_iff hW x y).1 (iff_of_true hxW hy))
    have hy'W : y' ∉ W := fun hy' => hyW (((side_iff hW y y').2 hs).2 hy')
    have hy'x : G.Adj y' x := by
      rw [← mem_neighborFinset, ← hyy'.2, mem_neighborFinset]; exact hyx
    rcases hTw y y' hyy' hyW with hK | hK
    · exact ⟨x, hx, y, hK, hyW, hyx.symm⟩
    · exact ⟨x, hx, y', hK, hy'W, hy'x.symm⟩
  · exact hRem _ (mem_filter.2 ⟨hmemE, fun x hx =>
      ⟨hW' x hx, fun h => h1 ⟨x, hx, h⟩, fun h => h2 ⟨x, hx, h⟩⟩⟩)

/-- Stage 1, case (ii): no collision between two vertices outside `W` with equal `W`-neighbourhoods. -/
theorem out_case (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) (hA : IsMaxCut G A)
    {W : Finset V} (hW : W = A ∨ W = Aᶜ) {K : Finset V}
    (hTw : ∀ y y', IsTwin G y y' → y ∉ W → y ∈ K ∨ y' ∈ K)
    (hPP : ∀ u v, IsType2Pair G A u v → u ∉ W → u ∈ K ∨ v ∈ K ∨
      ∃ p ∈ K, (G.Adj u p ∨ G.Adj v p) ∧ (p ∈ A ↔ u ∈ A))
    {u v : V} (huv : u ≠ v) (hu : u ∉ W) (hv : v ∉ W)
    (hN : G.neighborFinset u ∩ W = G.neighborFinset v ∩ W)
    (h : closedNbhd G u ∩ K = closedNbhd G v ∩ K) : False := by
  have hside := side_hyp hcub hA hW
  have hmem := side_iff hW
  have nat : ∀ x y, x ∉ W → y ∉ W → (x ∈ A ↔ y ∈ A) := fun x y hx hy =>
    (hmem x y).1 (iff_of_false hx hy)
  obtain ⟨w, huw, hwW, -⟩ := exists_nbr_in_side hcub hside hu u
  have hvw : G.Adj v w := by
    have : w ∈ G.neighborFinset v ∩ W :=
      hN ▸ mem_inter.2 ⟨(mem_neighborFinset _ _ _).2 huw, hwW⟩
    exact (mem_neighborFinset _ _ _).1 (mem_inter.1 this).1
  have hnadj : ¬G.Adj u v := fun hadj => not_triangle htf hadj huw hvw
  have huK : u ∉ K := fun hK => by
    have : u ∈ closedNbhd G v ∩ K := h ▸ mem_inter.2 ⟨closedNbhd_mem.2 (Or.inl rfl), hK⟩
    rcases closedNbhd_mem.1 (mem_inter.1 this).1 with e | e
    · exact huv e
    · exact hnadj e.symm
  have hvK : v ∉ K := fun hK => by
    have : v ∈ closedNbhd G u ∩ K := h.symm ▸ mem_inter.2 ⟨closedNbhd_mem.2 (Or.inl rfl), hK⟩
    rcases closedNbhd_mem.1 (mem_inter.1 this).1 with e | e
    · exact huv e.symm
    · exact hnadj e
  have twin_of_good : ∀ x y, x ≠ y → x ∉ W →
      G.neighborFinset x ∩ W = G.neighborFinset y ∩ W → IsGood G A x → IsTwin G x y := by
    intro x y hxy hx hNxy hg
    refine ⟨hxy, ?_⟩
    have hsub : G.neighborFinset x ⊆ G.neighborFinset y := by
      intro z hz
      have hzW : z ∈ W := by
        by_contra hzW
        exact (filter_eq_empty_iff.1 hg) hz (nat z x hzW hx)
      exact (mem_inter.1 (hNxy ▸ mem_inter.2 ⟨hz, hzW⟩ : z ∈ G.neighborFinset y ∩ W)).1
    exact eq_of_subset_of_card_le hsub
      (by rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hcub, hcub])
  by_cases hgu : IsGood G A u
  · rcases hTw u v (twin_of_good u v huv hu hN hgu) hu with h' | h'
    exacts [huK h', hvK h']
  by_cases hgv : IsGood G A v
  · rcases hTw v u (twin_of_good v u huv.symm hv hN.symm hgv) hv with h' | h'
    exacts [hvK h', huK h']
  have h2 : IsType2Pair G A u v := by
    refine ⟨huv, nat u v hu hv, hgu, hgv, ?_⟩
    have cross : ∀ x, x ∉ W → crossNbrs G A x = G.neighborFinset x ∩ W := by
      intro x hx; ext y
      simp only [crossNbrs, mem_filter, mem_inter]
      refine and_congr_right fun _ => ?_
      constructor
      · intro hy; by_contra hyW; exact hy (nat y x hyW hx)
      · intro hy hxy; exact hx (((hmem y x).2 hxy).1 hy)
    rw [cross u hu, cross v hv, hN]
  rcases hPP u v h2 hu with h' | h' | ⟨p, hp, hadj, hps⟩
  · exact huK h'
  · exact hvK h'
  · have hpW : p ∉ W := fun hpW => hu (((hmem p u).2 hps).1 hpW)
    have both : G.Adj u p ∧ G.Adj v p := by
      rcases hadj with ha | ha
      · refine ⟨ha, ?_⟩
        have : p ∈ closedNbhd G v ∩ K := h ▸ mem_inter.2 ⟨closedNbhd_mem.2 (Or.inr ha), hp⟩
        rcases closedNbhd_mem.1 (mem_inter.1 this).1 with e | e
        · exact absurd (e ▸ hp) hvK
        · exact e
      · refine ⟨?_, ha⟩
        have : p ∈ closedNbhd G u ∩ K := h.symm ▸ mem_inter.2 ⟨closedNbhd_mem.2 (Or.inr ha), hp⟩
        rcases closedNbhd_mem.1 (mem_inter.1 this).1 with e | e
        · exact absurd (e ▸ hp) huK
        · exact e
    have gen : ∀ x y, x ∉ W → G.neighborFinset x ∩ W = G.neighborFinset y ∩ W →
        G.Adj x p → G.Adj y p → G.neighborFinset x ⊆ G.neighborFinset y := by
      intro x y hx hNxy hxp hyp z hz
      by_cases hzW : z ∈ W
      · exact (mem_inter.1 (hNxy ▸ mem_inter.2 ⟨hz, hzW⟩ : z ∈ G.neighborFinset y ∩ W)).1
      · have hzp : z = p := Finset.card_le_one.1 (hside x) z
          (mem_filter.2 ⟨hz, iff_of_false hzW hx⟩) p
          (mem_filter.2 ⟨(mem_neighborFinset _ _ _).2 hxp, iff_of_false hpW hx⟩)
        rw [hzp]; exact (mem_neighborFinset _ _ _).2 hyp
    have htw : IsTwin G u v := ⟨huv, Finset.Subset.antisymm
      (gen u v hu hN both.1 both.2) (gen v u hv hN.symm both.2 both.1)⟩
    exact hgu (twins_good_same_side G hcub hA htw.1 htw.2).2.2.1

/-- Stage 1, abstract: a superset `K` of the side `W` repairing all collisions is a code. -/
theorem K_code (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) (hA : IsMaxCut G A)
    {W : Finset V} (hW : W = A ∨ W = Aᶜ) {K : Finset V} (hWK : W ⊆ K)
    (hTw : ∀ y y', IsTwin G y y' → y ∉ W → y ∈ K ∨ y' ∈ K)
    (hPE : ∀ e ∈ pairEdges G A W, ∃ x ∈ e, ∃ z ∈ K, z ∉ W ∧ G.Adj x z)
    (hPP : ∀ u v, IsType2Pair G A u v → u ∉ W → u ∈ K ∨ v ∈ K ∨
      ∃ p ∈ K, (G.Adj u p ∨ G.Adj v p) ∧ (p ∈ A ↔ u ∈ A))
    (hRem : ∀ e ∈ remEdges G A W, ∃ x ∈ e, ∃ z ∈ K, z ∉ W ∧ G.Adj x z) :
    IsIdentifyingCode G K := by
  refine ⟨side_trace_nonempty hcub (side_hyp hcub hA hW) hWK, fun u v h => ?_⟩
  by_contra huv
  rcases side_code_collision hcub htf (side_hyp hcub hA hW) hWK huv h with
    ⟨hu, hv, hadj⟩ | ⟨hu, hv, hN⟩
  · exact edge_case hcub htf hA hW hTw hPE hRem hu hv hadj h
  · exact out_case hcub htf hA hW hTw hPP huv hu hv hN h

/-- Remaining edges have `|H_e| ≥ 2`. -/
theorem two_le_repairers (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3)
    (hA : IsMaxCut G A) {W : Finset V} (hW : W = A ∨ W = Aᶜ) {e : Sym2 V}
    (he : e ∈ remEdges G A W) : 2 ≤ (repairers G A W e).card := by
  induction e using Sym2.ind with
  | h p q =>
    obtain ⟨hmem, hf⟩ := mem_filter.1 he
    have hpq : G.Adj p q := by simpa using hmem
    have hp := (hf p (Sym2.mem_mk_left p q)).1
    have hq := (hf q (Sym2.mem_mk_right p q)).1
    have hside : q ∈ A ↔ p ∈ A := (side_iff hW q p).1 (iff_of_true hq hp)
    obtain ⟨gp, hgp, hgps, hgpg⟩ := bad_has_good_cross_neighbour G hcub htf hA p q hpq hside
    obtain ⟨gq, hgq, hgqs, hgqg⟩ :=
      bad_has_good_cross_neighbour G hcub htf hA q p hpq.symm hside.symm
    have hgpW : gp ∉ W := fun h' => hgps ((side_iff hW gp p).1 (iff_of_true h' hp))
    have hgqW : gq ∉ W := fun h' => hgqs ((side_iff hW gq q).1 (iff_of_true h' hq))
    have hne : gp ≠ gq := by
      rintro rfl; exact not_triangle htf hpq hgp hgq
    calc 2 = ({gp, gq} : Finset V).card := (card_pair hne).symm
      _ ≤ _ := card_le_card (by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_filter.2 ⟨mem_univ _, hgpW, hgpg, p, Sym2.mem_mk_left p q, hgp.symm⟩
        · exact mem_filter.2 ⟨mem_univ _, hgqW, hgqg, q, Sym2.mem_mk_right p q, hgq.symm⟩)

/-- `e ∉ RW` for a twin of a double block: no item produces it. -/
theorem not_mem_RW (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) (hA : IsMaxCut G A)
    {W : Finset V} (hW : W = A ∨ W = Aᶜ) {e : V} (htw : IsTwinVertex G e)
    (hd : InDoubleBlock G e) : e ∉ RW G hcub htf hA W := by
  intro h
  simp only [RW, mem_union] at h
  rcases h with (h | h) | h
  · exact (Classical.choose_spec (twin_choice G hcub htf hA) W hW).2.1 e h |>.2 hd
  · exact (((Classical.choose_spec (peeling G hcub htf hA)).1 W hW).2.1 e h) htw
  · obtain ⟨f, hf, he⟩ := mem_biUnion.1
      ((Classical.choose_spec (hitting (remEdges G A W) (repairers G A W))).1 h)
    exact repairers_not_twin G hcub htf hA W hW f hf e he htw

/-- Stage 1: `K_W = W ∪ R_W ∪ c W` is a code, given the coverage clause of `double_labels`. -/
theorem stage1 (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) (hA : IsMaxCut G A)
    {W : Finset V} (hW : W = A ∨ W = Aᶜ) {c : Finset V}
    (hcov : ∀ u v, IsTwin G u v → u ∉ W → InDoubleBlock G u → u ∈ c ∨ v ∈ c) :
    IsIdentifyingCode G (W ∪ RW G hcub htf hA W ∪ c) := by
  have hT := Classical.choose_spec (twin_choice G hcub htf hA) W hW
  have hP := ((Classical.choose_spec (peeling G hcub htf hA)).1 W hW)
  have hI : item3 G (A := A) W ⊆ (remEdges G A W).biUnion (repairers G A W) ∧
      (∀ i ∈ remEdges G A W, 2 ≤ (repairers G A W i).card →
        (repairers G A W i ∩ item3 G (A := A) W).Nonempty) ∧ _ :=
    Classical.choose_spec (hitting (remEdges G A W) (repairers G A W))
  have hK : ∀ z, z ∈ W ∪ RW G hcub htf hA W ∪ c ↔
      z ∈ W ∨ z ∈ Classical.choose (twin_choice G hcub htf hA) W ∨
        z ∈ Classical.choose (peeling G hcub htf hA) W ∨ z ∈ item3 G (A := A) W ∨ z ∈ c := by
    intro z; simp only [RW, mem_union]; tauto
  refine K_code hcub htf hA hW (fun z hz => (hK z).2 (Or.inl hz)) ?_ ?_ ?_ ?_
  · intro y y' h hy
    by_cases hd : InDoubleBlock G y
    · rcases hcov y y' h hy hd with h | h
      · exact Or.inl ((hK y).2 (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      · exact Or.inr ((hK y').2 (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · rcases hT.2.2.1 y y' h hd hy with h | h
      · exact Or.inl ((hK y).2 (Or.inr (Or.inl h)))
      · exact Or.inr ((hK y').2 (Or.inr (Or.inl h)))
  · intro e he
    obtain ⟨x, hx, z, hz, hadj⟩ := hP.2.2.2 e he
    exact ⟨x, hx, z, (hK z).2 (Or.inr (Or.inr (Or.inl hz))), mem_compl.1 (hP.1 hz), hadj⟩
  · intro u v h2 hu
    rcases hP.2.2.1 u v h2 hu with h | h | ⟨p, hp, hadj, hside⟩
    · exact Or.inl ((hK u).2 (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inl ((hK v).2 (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr ⟨p, (hK p).2 (Or.inr (Or.inr (Or.inl hp))), hadj, hside⟩)
  · intro e he
    obtain ⟨z, hz⟩ := hI.2.1 e he (two_le_repairers hcub htf hA hW he)
    obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
    obtain ⟨-, hzW, -, x, hx, hzx⟩ := mem_filter.1 hz1
    exact ⟨x, hx, z, (hK z).2 (Or.inr (Or.inr (Or.inr (Or.inl hz2)))), hzW, hzx.symm⟩

end Stage1

/-! ### Stage 2 (checked in `Scratch.S2.SpecTest`; `a ∉ b` now comes from the spec) -/

section Stage2

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Per-block data used by stage 2, relative to a code candidate `K` and the removal set `b`. -/
def BlockOK (G : SimpleGraph V) [DecidableRel G.Adj] (K b : Finset V) (bD : V) : Prop :=
  ∃ x a y cD e, [x, a, bD, y, cD, e].Nodup ∧
    G.Adj a y ∧ G.Adj a cD ∧ G.Adj a e ∧ G.Adj bD y ∧ G.Adj bD cD ∧ G.Adj bD e ∧
    G.Adj x cD ∧ G.Adj x e ∧ ¬G.Adj x y ∧
    x ∈ K ∧ a ∈ K ∧ cD ∈ K ∧ e ∉ K ∧ x ∉ b ∧ a ∉ b ∧ cD ∉ b

/-- Stage 2: remove all of `b` from a code `K`, one block at a time (`double_block_code_of_adj`).
No block-disjointness is needed: the induction carries "the current set is a code". -/
theorem remove_all (hcub : G.IsRegularOfDegree 3) (K b : Finset V)
    (hK : IsIdentifyingCode G K) (hb : ∀ bD ∈ b, BlockOK G K b bD) :
    IsIdentifyingCode G (K \ b) := by
  suffices ∀ S ⊆ b, IsIdentifyingCode G (K \ S) from this b subset_rfl
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simpa using hK
  | insert bD S hbS ih =>
    intro hS
    have hD := ih ((subset_insert _ _).trans hS)
    obtain ⟨x, a, y, cD, e, hdist, hay, hac, hae, hby, hbc, hbe, hxc, hxe, hxy,
      hxK, haK, hcK, heK, hxb, hab, hcb⟩ := hb bD (hS (mem_insert_self _ _))
    have hd := hdist
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hd
    have hxS : x ∉ S := fun h => hxb (hS (mem_insert_of_mem h))
    have haS : a ∉ S := fun h => hab (hS (mem_insert_of_mem h))
    have hcS : cD ∉ S := fun h => hcb (hS (mem_insert_of_mem h))
    have := double_block_code_of_adj hcub hdist hay hac hae hby hbc hbe hxc hxe hxy (K \ S)
      (mem_sdiff.2 ⟨hxK, hxS⟩) (fun w _ => hD.1 w) (fun w w' _ _ h => hD.2 w w' h)
    convert this using 1
    ext z
    simp only [mem_sdiff, mem_insert, mem_union, mem_singleton, not_or]
    constructor
    · rintro ⟨hz, hne, hzS⟩
      by_cases h1 : z = a
      · exact Or.inr (Or.inl h1)
      by_cases h2 : z = cD
      · exact Or.inr (Or.inr h2)
      refine Or.inl ⟨⟨hz, hzS⟩, h1, hne, h2, ?_⟩
      rintro rfl; exact heK hz
    · rintro (⟨⟨hz, hzS⟩, h1, h2, h3, h4⟩ | rfl | rfl)
      · exact ⟨hz, h2, hzS⟩
      · exact ⟨haK, fun h => by first | exact hd.2.1.1 h | exact hd.2.1.1 h.symm, haS⟩
      · exact ⟨hcK, fun h => by first | exact hd.2.2.1.2.1 h | exact hd.2.2.1.2.1 h.symm, hcS⟩

/-- Bridge from the strengthened `double_labels` per-block clause to `BlockOK`. `x ∉ b` is
derived (cubic + `¬G.Adj x y`); distinctness from cubic; `e ∉ K` from `heK`. -/
theorem blockOK_of_labels (hcub : G.IsRegularOfDegree 3) {W K b c : Finset V}
    (hbW : b ⊆ W) (hcW : c ⊆ Wᶜ) (hWK : W ⊆ K) (hcK : c ⊆ K)
    (hlab : ∀ bD ∈ b, ∃ cD ∈ c, ∃ x a y e, x ∈ W ∧ a ∈ W ∧ a ∉ b ∧ y ∉ W ∧ e ∉ W ∧ e ∉ c ∧
      ¬G.Adj x y ∧ G.neighborFinset a = {y, cD, e} ∧ G.neighborFinset bD = {y, cD, e} ∧
      G.neighborFinset cD = {x, a, bD} ∧ G.neighborFinset e = {x, a, bD})
    (heK : ∀ e, e ∉ W → e ∉ c → InDoubleBlock G e → IsTwinVertex G e → e ∉ K) :
    ∀ bD ∈ b, BlockOK G K b bD := by
  intro bD hbD
  obtain ⟨cD, hcD, x, a, y, e, hx, ha, hanb, hy, he, hec, hxy, hNa, hNb, hNc, hNe⟩ := hlab bD hbD
  have card3 : ∀ v, (G.neighborFinset v).card = 3 := fun v => by
    rw [card_neighborFinset_eq_degree, hcub v]
  obtain ⟨hyc, hye, hce⟩ := distinct_of_card3 (hNa ▸ card3 a)
  obtain ⟨hxa, hxb, hab⟩ := distinct_of_card3 (hNc ▸ card3 cD)
  have hcDW : cD ∉ W := fun h => (mem_compl.1 (hcW hcD)) h
  have ne_in_out : ∀ p q, p ∈ W → q ∉ W → p ≠ q := fun p q hp hq h => hq (h ▸ hp)
  have adj : ∀ v w, w ∈ G.neighborFinset v → G.Adj v w := fun v w h => (mem_neighborFinset _ _ _).1 h
  have hdist : [x, a, bD, y, cD, e].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    exact ⟨⟨hxa, hxb, ne_in_out _ _ hx hy, ne_in_out _ _ hx hcDW, ne_in_out _ _ hx he⟩,
      ⟨hab, ne_in_out _ _ ha hy, ne_in_out _ _ ha hcDW, ne_in_out _ _ ha he⟩,
      ⟨ne_in_out _ _ (hbW hbD) hy, ne_in_out _ _ (hbW hbD) hcDW, ne_in_out _ _ (hbW hbD) he⟩,
      ⟨hyc, hye⟩, hce, by simp⟩
  -- `x ∉ b`: otherwise `x` has a twin `a'` adjacent to `cD`, forcing `N x = N a ∋ y`.
  have hxnb : x ∉ b := by
    intro hxb'
    obtain ⟨c', -, x', a', y', e', -, -, -, -, -, -, -, hNa', hNx, hNc', -⟩ := hlab x hxb'
    have ha'x : a' ≠ x := (distinct_of_card3 (hNc' ▸ card3 c')).2.2
    have hcx : cD ∈ G.neighborFinset x := (mem_neighborFinset _ _ _).2
      (adj cD x (by rw [hNc]; simp)).symm
    have hca' : a' ∈ G.neighborFinset cD := by
      rw [mem_neighborFinset]; apply G.adj_symm; rw [← mem_neighborFinset, hNa', ← hNx]; exact hcx
    rw [hNc] at hca'
    simp only [mem_insert, mem_singleton] at hca'
    have hNxa : G.neighborFinset x = G.neighborFinset a ∨ G.neighborFinset x = G.neighborFinset bD := by
      rcases hca' with h | h | h
      · exact absurd h ha'x
      · left; rw [hNx, ← hNa', h]
      · right; rw [hNx, ← hNa', h]
    apply hxy
    rw [← mem_neighborFinset]
    rcases hNxa with h | h <;> rw [h] <;> simp [hNa, hNb]
  have hD : InDoubleBlock G e :=
    ⟨a, bD, cD, e, ⟨⟨hab, by rw [hNa, hNb]⟩, ⟨hce, by rw [hNc, hNe]⟩,
      adj _ _ (by rw [hNa]; simp), adj _ _ (by rw [hNa]; simp)⟩,
      Or.inl (adj _ _ (by rw [hNa]; simp))⟩
  have hTv : IsTwinVertex G e := ⟨cD, ⟨fun h => hce h.symm, by rw [hNe, hNc]⟩⟩
  refine ⟨x, a, y, cD, e, hdist, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hxy, hWK hx, hWK ha, hcK hcD,
    heK e he hec hD hTv, hxnb, hanb, fun h => hcDW (hbW h)⟩
  all_goals first
    | exact adj _ _ (by rw [hNa]; simp)
    | exact adj _ _ (by rw [hNb]; simp)
    | exact (adj _ _ (by rw [hNc]; simp)).symm
    | exact (adj _ _ (by rw [hNe]; simp)).symm

end Stage2

/-- **L11a body.** With the strengthened `double_labels` output (`c`, `b`, coverage, per-block
labels with `a ∉ b`), `(W ∪ R_W ∪ c) \ b` is an identifying code. Paste-ready for
`codes_identifying` in `ICE.Assembly`. -/
theorem codes_identifying_aux {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V}
    (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) (hA : IsMaxCut G A)
    {W : Finset V} (hW : W = A ∨ W = Aᶜ) {c b : Finset V}
    (hbW : b ⊆ W) (hcW : c ⊆ Wᶜ)
    (hcov : ∀ u v, IsTwin G u v → u ∉ W → InDoubleBlock G u → u ∈ c ∨ v ∈ c)
    (hlab : ∀ bD ∈ b, ∃ cD ∈ c, ∃ x a y e, x ∈ W ∧ a ∈ W ∧ a ∉ b ∧ y ∉ W ∧ e ∉ W ∧ e ∉ c ∧
      ¬G.Adj x y ∧ G.neighborFinset a = {y, cD, e} ∧ G.neighborFinset bD = {y, cD, e} ∧
      G.neighborFinset cD = {x, a, bD} ∧ G.neighborFinset e = {x, a, bD}) :
    IsIdentifyingCode G ((W ∪ RW G hcub htf hA W ∪ c) \ b) := by
  refine remove_all hcub _ b (stage1 hcub htf hA hW hcov)
    (blockOK_of_labels hcub hbW hcW (fun z hz => mem_union_left _ (mem_union_left _ hz))
      (fun z hz => mem_union_right _ hz) hlab ?_)
  intro e he hec hd ht hK'
  rcases mem_union.1 hK' with h | h
  · rcases mem_union.1 h with h | h
    · exact he h
    · exact not_mem_RW hcub htf hA hW ht hd h
  · exact hec h

/-- **L11a** (with L4, L5, L6a, L7d, L10): `C_A` and `C_B` are identifying codes. Statement and
argument order as in the former `ICE.Assembly` declaration. -/
theorem codes_identifying (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V}
    (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3)
    (hK : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) (hA : IsMaxCut G A)
    (W : Finset V) (hW : W = A ∨ W = Aᶜ) :
    IsIdentifyingCode G (CW G hconn hcub htf hK hA W) := by
  obtain ⟨hbW, hcW, -, hcov, hlab⟩ :=
    Classical.choose_spec (Classical.choose_spec (double_labels G hconn hcub htf hK hA)) W hW
  exact codes_identifying_aux hcub htf hA hW hbW hcW hcov hlab

end IdentifyingCodeEquality

#print axioms IdentifyingCodeEquality.codes_identifying
