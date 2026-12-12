import ICE.Lib
import ICE.Peeling
import Mathlib.Data.Sym.Card

/-! Module `ICE.Assembly`: lines 1300–end of `workers/L1/Assembly.lean` v4 (sha256 fd6cfe24…e780e).
Its lines 1–1299 are `ICE.Lib` (Lib.lean, sha256 5b990150…f4ffe) plus `import Mathlib.Data.Sym.Card`.
Shared project set up by S1, 2026-12-12 CET. -/

/-! ---------------------------------------------------------------------------
Assembly skeleton built on `formalization/Lib.lean` (sha256 5b990150…f4ffe), L1.
--------------------------------------------------------------------------- -/

namespace IdentifyingCodeEquality

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! # Proof assembly and supporting lemmas

The final theorem is assembled from these lemmas in `ICE.Main`. -/

section Objects

open scoped Classical

variable (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)

/-- Cross neighbours of `x` with respect to the cut `A`. -/
noncomputable def crossNbrs (x : V) : Finset V :=
  (G.neighborFinset x).filter fun y => ¬(y ∈ A ↔ x ∈ A)

/-- Type-2 pair: two bad vertices on the same side with the same cross neighbours. -/
def IsType2Pair (u v : V) : Prop :=
  u ≠ v ∧ (u ∈ A ↔ v ∈ A) ∧ ¬IsGood G A u ∧ ¬IsGood G A v ∧ crossNbrs G A u = crossNbrs G A v

def InType2Pair (x : V) : Prop := ∃ y, IsType2Pair G A x y

/-- Square good vertex: a cross neighbour of a type-2 pair. -/
def IsSquareGood (x : V) : Prop := ∃ u v, IsType2Pair G A u v ∧ x ∈ crossNbrs G A u

def IsSquareVertex (x : V) : Prop := InType2Pair G A x ∨ IsSquareGood G A x

def IsTwinVertex (x : V) : Prop := ∃ y, IsTwin G x y

/-- `x` is a port (common neighbour) of a twin pair. -/
def IsPort (x : V) : Prop := ∃ y y', IsTwin G y y' ∧ G.Adj y x

/-- Double block: twins `y, y'` two of whose ports `a, b` are twins. Its six vertices are
`N(y) ∪ N(a)`. -/
def IsDoubleBlock (y y' a b : V) : Prop :=
  IsTwin G y y' ∧ IsTwin G a b ∧ G.Adj y a ∧ G.Adj y b

def InDoubleBlock (x : V) : Prop :=
  ∃ y y' a b, IsDoubleBlock G y y' a b ∧ (G.Adj y x ∨ G.Adj a x)

/-- Twin of a single block. -/
def IsSingleTwin (x : V) : Prop := IsTwinVertex G x ∧ ¬InDoubleBlock G x

def IsBadPort (x : V) : Prop := IsPort G x ∧ ¬IsGood G A x

/-- External end of a terminal internal edge (other end in a type-2 pair). -/
def IsTerminalEnd (x : V) : Prop :=
  ¬InType2Pair G A x ∧ ∃ y, G.Adj x y ∧ (x ∈ A ↔ y ∈ A) ∧ InType2Pair G A y

/-- Remaining internal edges of side `W`: both ends in `W`, no end in a type-2 pair or a
bad port. -/
noncomputable def remEdges (W : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ W ∧ ¬InType2Pair G A x ∧ ¬IsBadPort G A x

/-- `H_e`: good vertices of the other side adjacent to an end of `e`. -/
noncomputable def repairers (W : Finset V) (e : Sym2 V) : Finset V :=
  univ.filter fun z => z ∉ W ∧ IsGood G A z ∧ ∃ x ∈ e, G.Adj z x

/-- `U_W`. -/
noncomputable def Urem (W : Finset V) : Finset V := (remEdges G A W).biUnion (repairers G A W)

def IsRemEnd (x : V) : Prop := ∃ e ∈ remEdges G A A ∪ remEdges G A Aᶜ, x ∈ e

/-- Type-2 pairs as unordered pairs (`S`). -/
noncomputable def pairs : Finset (Sym2 V) :=
  univ.filter fun p => ∃ u v, p = s(u, v) ∧ IsType2Pair G A u v

/-- `E(S)` on side `W`: internal edges inside `W` meeting a pair vertex. -/
noncomputable def pairEdges (W : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => (∀ x ∈ e, x ∈ W) ∧ ∃ x ∈ e, InType2Pair G A x

/-- `T(S)`: internal edges with exactly one end in a pair. -/
noncomputable def terminalEdges : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => (∀ x ∈ e, ∀ y ∈ e, (x ∈ A ↔ y ∈ A)) ∧
    (∃ x ∈ e, InType2Pair G A x) ∧ ∃ y ∈ e, ¬InType2Pair G A y

/-- Single-block twin pairs whose twins lie outside `W`. -/
noncomputable def singlePairs (W : Finset V) : Finset (Sym2 V) :=
  univ.filter fun p => ∃ y y', p = s(y, y') ∧ IsTwin G y y' ∧ ¬InDoubleBlock G y ∧ y ∉ W

/-- `R` repairs the internal edge `e` (some end has a neighbour in `R`), L5e. -/
def RepairsEdge (R : Finset V) (e : Sym2 V) : Prop := ∃ x ∈ e, ∃ z ∈ R, G.Adj x z

/-- `R` repairs the collision of the type-2 pair `u, v`: it contains `u`, `v` or a partner. -/
def RepairsPair (R : Finset V) (u v : V) : Prop :=
  u ∈ R ∨ v ∈ R ∨ ∃ p ∈ R, (G.Adj u p ∨ G.Adj v p) ∧ (p ∈ A ↔ u ∈ A)

/-- A good port of a single block that receives the base unit of `α`: all good ports, except
that when all three ports are good, the canonical one `(N y).toList.head?` is excluded
(paper: exactly two good ports get base 1). `N y` is the same finset for both twins. -/
def IsBasePort (x : V) : Prop :=
  ∃ y y', IsTwin G y y' ∧ ¬InDoubleBlock G y ∧ G.Adj y x ∧ IsGood G A x ∧
    ¬((∀ z ∈ G.neighborFinset y, IsGood G A z) ∧ (G.neighborFinset y).toList.head? = some x)

/-- Allocation `α` (capacity 2), proof.md L11b. -/
noncomputable def alloc (v : V) : ℕ :=
  if IsSquareVertex G A v ∨ IsTerminalEnd G A v ∨ IsRemEnd G A v ∨ IsSingleTwin G v then 2
  else if IsBasePort G A v then
    1 + (if v ∈ Urem G A A ∪ Urem G A Aᶜ then 1 else 0)
  else if IsGood G A v ∧ v ∈ Urem G A A ∪ Urem G A Aᶜ then 1
  else 0

end Objects

section PeelingGraph

open scoped Classical

variable (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)

/-- The same-side neighbour of a bad vertex (the vertex itself if there is none). -/
noncomputable def ptnr (x : V) : V :=
  if h : ∃ y, G.Adj x y ∧ (y ∈ A ↔ x ∈ A) then h.choose else x

/-- Type-2 pairs (unordered) as a type. -/
abbrev PairT := {p : Sym2 V // p ∈ pairs G A}

/-- The two vertices of a type-2 pair, in the order of a fixed representative. -/
noncomputable def vtx (p : PairT G A) (i : Fin 2) : V := if i = 0 then p.1.out.1 else p.1.out.2

/-- The internal edge at the `i`-th vertex of `p`. -/
noncomputable def ped (p : PairT G A) (i : Fin 2) : Sym2 V :=
  s(vtx G A p i, ptnr G A (vtx G A p i))

variable {G A}

lemma not_good_iff {x : V} : ¬IsGood G A x ↔ ∃ y, G.Adj x y ∧ (y ∈ A ↔ x ∈ A) := by
  unfold IsGood
  rw [← Finset.not_nonempty_iff_eq_empty, not_not]
  constructor
  · rintro ⟨y, hy⟩; rw [mem_filter, mem_neighborFinset] at hy; exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩; exact ⟨y, by rw [mem_filter, mem_neighborFinset]; exact hy⟩

lemma ptnr_spec {x : V} (hx : ¬IsGood G A x) :
    G.Adj x (ptnr G A x) ∧ (ptnr G A x ∈ A ↔ x ∈ A) := by
  have h := not_good_iff.1 hx
  unfold ptnr; rw [dif_pos h]; exact h.choose_spec

lemma ptnr_unique (hcub : G.IsRegularOfDegree 3) (hA : IsMaxCut G A) {x y : V}
    (hx : ¬IsGood G A x) (hy : G.Adj x y) (hs : y ∈ A ↔ x ∈ A) : y = ptnr G A x := by
  by_contra h
  obtain ⟨h1, h2⟩ := ptnr_spec hx
  exact not_two_own G hcub hA h hy h1 hs h2

lemma ptnr_ptnr (hcub : G.IsRegularOfDegree 3) (hA : IsMaxCut G A) {x : V}
    (hx : ¬IsGood G A x) : ptnr G A (ptnr G A x) = x := by
  obtain ⟨h1, h2⟩ := ptnr_spec hx
  have hb : ¬IsGood G A (ptnr G A x) := not_good_iff.2 ⟨x, G.adj_symm h1, h2.symm⟩
  exact (ptnr_unique hcub hA hb (G.adj_symm h1) h2.symm).symm

lemma t2_symm {u v : V} (h : IsType2Pair G A u v) : IsType2Pair G A v u :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.2.1, h.2.2.1, h.2.2.2.2.symm⟩

lemma mem_crossNbrs {x y : V} : y ∈ crossNbrs G A x ↔ G.Adj x y ∧ ¬(y ∈ A ↔ x ∈ A) := by
  simp [crossNbrs, mem_filter, mem_neighborFinset]

lemma two_cross (hcub : G.IsRegularOfDegree 3) (hA : IsMaxCut G A) (x : V) :
    ∃ a b, a ≠ b ∧ a ∈ crossNbrs G A x ∧ b ∈ crossNbrs G A x := by
  have h := two_le_cross hcub (card_internal_le_one G hcub hA) x
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 h
  rw [mem_filter, mem_neighborFinset] at ha hb
  exact ⟨a, b, hab, mem_crossNbrs.2 ha, mem_crossNbrs.2 hb⟩

lemma t2_mate_unique (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) (hA : IsMaxCut G A)
    {w y y' : V} (h : IsType2Pair G A w y) (h' : IsType2Pair G A w y') : y = y' := by
  by_contra hne
  obtain ⟨a, b, hab, ha, hb⟩ := two_cross hcub hA w
  have ha' : a ∈ crossNbrs G A y := by rw [← h.2.2.2.2]; exact ha
  have hb' : b ∈ crossNbrs G A y := by rw [← h.2.2.2.2]; exact hb
  have ha'' : a ∈ crossNbrs G A y' := by rw [← h'.2.2.2.2]; exact ha
  rw [mem_crossNbrs] at ha hb ha' hb' ha''
  exact type2_no_third G hcub htf hA h.1 h.2.2.1 h.2.2.2.1 h.2.1 hab ha.1 ha'.1 hb.1 hb'.1 ha.2
    hb.2 (G.adj_symm ha''.1) h'.1.symm (Ne.symm hne) h'.2.2.2.1

lemma vtx_mk (p : PairT G A) : s(vtx G A p 0, vtx G A p 1) = p.1 := by
  simp only [vtx, if_pos rfl, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false]
  exact Quot.out_eq _

lemma vtx_t2 (p : PairT G A) : IsType2Pair G A (vtx G A p 0) (vtx G A p 1) := by
  obtain ⟨u, v, he, h⟩ := (mem_filter.1 p.2).2
  rcases Sym2.eq_iff.1 ((vtx_mk p).trans he) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact h
  · rw [h1, h2]; exact t2_symm h

lemma vtx_mate (p : PairT G A) (i : Fin 2) : ∃ m, IsType2Pair G A (vtx G A p i) m := by
  fin_cases i
  · exact ⟨_, vtx_t2 p⟩
  · exact ⟨_, t2_symm (vtx_t2 p)⟩

lemma vtx_bad (p : PairT G A) (i : Fin 2) : ¬IsGood G A (vtx G A p i) := by
  obtain ⟨m, h⟩ := vtx_mate p i; exact h.2.2.1

lemma vtx_side (p : PairT G A) (i : Fin 2) : vtx G A p i ∈ A ↔ vtx G A p 0 ∈ A := by
  fin_cases i
  · exact Iff.rfl
  · exact (vtx_t2 p).2.1.symm

lemma vtx_cross (p : PairT G A) (i : Fin 2) :
    crossNbrs G A (vtx G A p i) = crossNbrs G A (vtx G A p 0) := by
  fin_cases i
  · rfl
  · exact (vtx_t2 p).2.2.2.2.symm

lemma vtx_mem (p : PairT G A) (i : Fin 2) : vtx G A p i ∈ p.1 := by
  rw [← vtx_mk p]; fin_cases i
  · exact Sym2.mem_mk_left _ _
  · exact Sym2.mem_mk_right _ _

lemma exists_vtx_eq {p : PairT G A} {w : V} (hw : w ∈ p.1) : ∃ i, vtx G A p i = w := by
  rw [← vtx_mk p, Sym2.mem_iff] at hw
  rcases hw with h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩

lemma pair_eq_of_vtx (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) (hA : IsMaxCut G A)
    {p : PairT G A} {i : Fin 2} {w m : V} (hw : IsType2Pair G A w m) (hi : vtx G A p i = w) :
    p.1 = s(w, m) := by
  have hp := vtx_t2 p
  rw [← vtx_mk p]
  fin_cases i
  · simp only [Fin.zero_eta] at hi
    rw [hi] at hp ⊢
    rw [t2_mate_unique hcub htf hA hp hw]
  · simp only [Fin.mk_one] at hi
    have hp' := t2_symm hp
    rw [hi] at hp' ⊢
    rw [t2_mate_unique hcub htf hA hp' hw, Sym2.eq_swap]

lemma vtx_inj (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) (hA : IsMaxCut G A)
    {x y : PairT G A × Fin 2} (h : vtx G A x.1 x.2 = vtx G A y.1 y.2) : x = y := by
  obtain ⟨p, i⟩ := x
  obtain ⟨q, j⟩ := y
  try simp only at h
  obtain ⟨m, hm⟩ := vtx_mate p i
  have hpq : p = q := Subtype.ext ((pair_eq_of_vtx hcub htf hA hm rfl).trans
    (pair_eq_of_vtx hcub htf hA (h ▸ hm) h.symm).symm)
  subst hpq
  have hp := (vtx_t2 p).1
  refine Prod.ext rfl ?_
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h hp | exact absurd h.symm hp

lemma ped_ne (htf : G.CliqueFree 3) (hcub : G.IsRegularOfDegree 3) (hA : IsMaxCut G A)
    (p : PairT G A) : ped G A p 0 ≠ ped G A p 1 := by
  intro h
  have hp := vtx_t2 p
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact hp.1 h1
  · have hadj : G.Adj (vtx G A p 1) (vtx G A p 0) := by
      rw [h1]; exact (ptnr_spec (vtx_bad p 1)).1
    obtain ⟨a, -, -, ha, -⟩ := two_cross hcub hA (vtx G A p 0)
    have ha' : a ∈ crossNbrs G A (vtx G A p 1) := by rw [hp.2.2.2.2.symm]; exact ha
    rw [mem_crossNbrs] at ha ha'
    exact not_triangle htf hadj ha'.1 ha.1

lemma ped_three (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) (hA : IsMaxCut G A)
    (x y z : PairT G A × Fin 2) (hxy : ped G A x.1 x.2 = ped G A y.1 y.2)
    (hxz : ped G A x.1 x.2 = ped G A z.1 z.2) : x = y ∨ x = z ∨ y = z := by
  have hy : vtx G A y.1 y.2 ∈ ped G A x.1 x.2 := by rw [hxy]; exact Sym2.mem_mk_left _ _
  have hz : vtx G A z.1 z.2 ∈ ped G A x.1 x.2 := by rw [hxz]; exact Sym2.mem_mk_left _ _
  rw [ped, Sym2.mem_iff] at hy hz
  rcases hy with hy | hy
  · exact Or.inl (vtx_inj hcub htf hA hy.symm)
  rcases hz with hz | hz
  · exact Or.inr (Or.inl (vtx_inj hcub htf hA hz.symm))
  · exact Or.inr (Or.inr (vtx_inj hcub htf hA (hy.trans hz.symm)))

lemma T_le (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) (hA : IsMaxCut G A)
    (S : Finset (PairT G A)) (hS : ∀ p, p ∈ S) :
    Peeling.T (ped G A) S ≤ (terminalEdges G A).card := by
  unfold Peeling.T
  apply card_le_card_of_injOn (fun x => ped G A x.1 x.2)
  · intro x hx
    have hx := mem_filter.1 (Finset.mem_coe.mp hx)
    have hxT := hx.2
    obtain ⟨p, i⟩ := x
    simp only
    have hb := vtx_bad p i
    obtain ⟨h1, h2⟩ := ptnr_spec hb
    rw [Finset.mem_coe, terminalEdges, mem_filter]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_edgeFinset]; exact h1
    · intro a ha b hb'
      rw [ped, Sym2.mem_iff] at ha hb'
      rcases ha with h | h <;> rcases hb' with h' | h' <;> rw [h, h'] <;> first | exact Iff.rfl | exact h2 | exact h2.symm
    · obtain ⟨m, hm⟩ := vtx_mate p i
      exact ⟨vtx G A p i, Sym2.mem_mk_left _ _, m, hm⟩
    · refine ⟨ptnr G A (vtx G A p i), Sym2.mem_mk_right _ _, ?_⟩
      rintro ⟨m, hm⟩
      let p' : PairT G A := ⟨s(ptnr G A (vtx G A p i), m),
        mem_filter.2 ⟨mem_univ _, _, m, rfl, hm⟩⟩
      obtain ⟨i', hi'⟩ := exists_vtx_eq (p := p') (w := ptnr G A (vtx G A p i))
        (Sym2.mem_mk_left _ _)
      have hend : ((p', i') : PairT G A × Fin 2) ∈ Peeling.ends S :=
        Peeling.mem_ends.2 (hS p')
      have heq := hxT (p', i') hend (by
        show ped G A p' i' = ped G A p i
        rw [ped, hi', ptnr_ptnr hcub hA hb, Sym2.eq_swap]; rfl)
      have h3 := congrArg (fun x : PairT G A × Fin 2 => vtx G A x.1 x.2) heq
      simp only [hi'] at h3
      exact G.ne_of_adj h1 h3.symm
  · intro x hx y hy hxy
    have hx := mem_filter.1 (Finset.mem_coe.mp hx)
    have hy := mem_filter.1 (Finset.mem_coe.mp hy)
    exact (hx.2 y hy.1 hxy.symm).symm

theorem peeling_graph (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) (hA : IsMaxCut G A) :
    ∃ R : Finset V → Finset V,
      (∀ W, W = A ∨ W = Aᶜ →
        R W ⊆ Wᶜ ∧ (∀ x ∈ R W, ¬IsTwinVertex G x) ∧ (∀ u v, IsType2Pair G A u v → u ∉ W → RepairsPair G A (R W) u v) ∧
        ∀ e ∈ pairEdges G A W, RepairsEdge G (R W) e) ∧
      3 * ((R A).card + (R Aᶜ).card) ≤ 4 * (pairs G A).card + (terminalEdges G A).card := by
  set S : Finset (PairT G A) := (pairs G A).attach with hS
  obtain ⟨Q, K, hQ, hK, hcard⟩ :=
    Peeling.peel (ed := ped G A) (ped_ne htf hcub hA) (ped_three hcub htf hA) S
  have hsq : ∀ p : PairT G A, ∃ a, a ∈ crossNbrs G A (vtx G A p 0) := fun p => by
    obtain ⟨a, -, -, ha, -⟩ := two_cross hcub hA (vtx G A p 0); exact ⟨a, ha⟩
  choose sq hsq using hsq
  have hsq_adj : ∀ p i, G.Adj (vtx G A p i) (sq p) := fun p i => by
    have := hsq p; rw [← vtx_cross p i, mem_crossNbrs] at this; exact this.1
  have hends : ∀ x : PairT G A × Fin 2, x ∈ Peeling.ends S := fun x =>
    Peeling.mem_ends.2 (mem_attach _ _)
  let R : Finset V → Finset V := fun W =>
    (Q.filter fun q => vtx G A q 0 ∈ W).image sq ∪
      (K.filter fun k => vtx G A k.1 k.2 ∉ W).image fun k => vtx G A k.1 k.2
  have hRk : ∀ W, ∀ k ∈ K, vtx G A k.1 k.2 ∉ W → vtx G A k.1 k.2 ∈ R W := fun W k hk h =>
    mem_union_right _ (mem_image.2 ⟨k, mem_filter.2 ⟨hk, h⟩, rfl⟩)
  have hRq : ∀ W, ∀ q ∈ Q, vtx G A q 0 ∈ W → sq q ∈ R W := fun W q hq h =>
    mem_union_left _ (mem_image.2 ⟨q, mem_filter.2 ⟨hq, h⟩, rfl⟩)
  refine ⟨R, fun W hW => ?_, ?_⟩
  · have hsW : ∀ x y : V, (x ∈ A ↔ y ∈ A) → (x ∈ W ↔ y ∈ W) := by
      rcases hW with rfl | rfl <;> (try simp only [mem_compl]) <;> tauto
    have hcW : ∀ x y : V, ¬(x ∈ A ↔ y ∈ A) → ¬(x ∈ W ↔ y ∈ W) := by
      rcases hW with rfl | rfl <;> (try simp only [mem_compl]) <;> tauto
    have hinW : ∀ x y : V, x ∈ W → y ∈ W → (x ∈ A ↔ y ∈ A) := by
      rcases hW with rfl | rfl <;> (try simp only [mem_compl]) <;> tauto
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hz
      rw [mem_compl]
      rcases mem_union.1 hz with hz | hz
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 hz
        have h1 := (mem_filter.1 hq).2
        have h2 := (mem_crossNbrs.1 (hsq q)).2
        exact fun h => hcW _ _ h2 (iff_of_true h h1)
      · obtain ⟨k, hk, rfl⟩ := mem_image.1 hz
        exact (mem_filter.1 hk).2
    · intro z hz ⟨y, hy⟩
      rcases mem_union.1 hz with hz | hz
      · obtain ⟨q, -, rfl⟩ := mem_image.1 hz
        exact at_most_one_bad_port G hcub htf hA hy.1 hy.2 (vtx_t2 q).1
          (G.adj_symm (hsq_adj q 0)) (G.adj_symm (hsq_adj q 1)) (vtx_bad q 0) (vtx_bad q 1)
      · obtain ⟨k, -, rfl⟩ := mem_image.1 hz
        exact vtx_bad k.1 k.2 (twins_good_same_side G hcub hA hy.1 hy.2).2.2.1
    · intro u v huv hu
      let p : PairT G A := ⟨s(u, v), mem_filter.2 ⟨mem_univ _, u, v, rfl, huv⟩⟩
      obtain ⟨k, hk, hk'⟩ := hK p (mem_attach _ _)
      have hvW : v ∉ W := fun h => hu ((hsW u v huv.2.1).2 h)
      have hsmem : ∀ x, x ∈ s(u, v) → x ∉ W := fun x hx => by
        rcases Sym2.mem_iff.1 hx with rfl | rfl
        · exact hu
        · exact hvW
      have huv' : vtx G A k.1 k.2 ∈ s(u, v) → RepairsPair G A (R W) u v := fun hx => by
        have hxR := hRk W k hk (hsmem _ hx)
        rcases Sym2.mem_iff.1 hx with h | h
        · exact Or.inl (h ▸ hxR)
        · exact Or.inr (Or.inl (h ▸ hxR))
      rcases hk' with h | ⟨i, h⟩
      · apply huv'
        have h' : k.1.1 = s(u, v) := congrArg Subtype.val h
        have := vtx_mem k.1 k.2
        rwa [h'] at this
      · have hw : vtx G A p i ∈ s(u, v) := vtx_mem p i
        have hwW := hsmem _ hw
        obtain ⟨hadj, hside⟩ := ptnr_spec (vtx_bad p i)
        have hwA : vtx G A p i ∈ A ↔ u ∈ A := by
          rcases Sym2.mem_iff.1 hw with h | h
          · rw [h]
          · rw [h]; exact huv.2.1.symm
        have hx : s(vtx G A p i, ptnr G A (vtx G A p i)) =
            s(vtx G A k.1 k.2, ptnr G A (vtx G A k.1 k.2)) := h
        rcases Sym2.eq_iff.1 hx with ⟨hx1, -⟩ | ⟨hx1, hx2⟩
        · apply huv'
          rw [← hx1]; exact hw
        · have hkW : vtx G A k.1 k.2 ∉ W := by
            rw [← hx2]
            exact fun h' => hwW ((hsW _ _ hside).1 h')
          refine Or.inr (Or.inr ⟨vtx G A k.1 k.2, hRk W k hk hkW, ?_, ?_⟩)
          · have hadj' : G.Adj (vtx G A p i) (vtx G A k.1 k.2) := by rw [← hx2]; exact hadj
            rcases Sym2.mem_iff.1 hw with h | h
            · rw [h] at hadj'; exact Or.inl hadj'
            · rw [h] at hadj'; exact Or.inr hadj'
          · rw [← hx2]; exact hside.trans hwA
    · intro e he
      obtain ⟨he1, he2, x, hxe, y, hxy⟩ := mem_filter.1 he
      obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hxe
      have hadj : G.Adj x z := by simpa using he1
      have hxW := he2 x (Sym2.mem_mk_left _ _)
      have hzW := he2 z (Sym2.mem_mk_right _ _)
      have hz : z = ptnr G A x := ptnr_unique hcub hA hxy.2.2.1 hadj (hinW z x hzW hxW)
      let p : PairT G A := ⟨s(x, y), mem_filter.2 ⟨mem_univ _, x, y, rfl, hxy⟩⟩
      obtain ⟨i, hi⟩ := exists_vtx_eq (p := p) (w := x) (Sym2.mem_mk_left _ _)
      obtain ⟨q, hq, j, hj⟩ := hQ (p, i) (hends _)
      have hed : ped G A q j = s(x, z) := by
        rw [hj]; show s(vtx G A p i, ptnr G A (vtx G A p i)) = _
        rw [hi, hz]
      have hv : vtx G A q j ∈ s(x, z) := by rw [← hed]; exact Sym2.mem_mk_left _ _
      have hvW := he2 _ hv
      refine ⟨vtx G A q j, hv, sq q, hRq W q hq ?_, hsq_adj q j⟩
      exact (hsW _ _ (vtx_side q j)).1 hvW
  · have hc : ∀ W, (R W).card ≤ (Q.filter fun q => vtx G A q 0 ∈ W).card +
        (K.filter fun k => vtx G A k.1 k.2 ∉ W).card := fun W =>
      (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
    have hQc : (Q.filter fun q => vtx G A q 0 ∈ A).card +
        (Q.filter fun q => vtx G A q 0 ∈ Aᶜ).card = Q.card := by
      rw [← card_filter_add_card_filter_not (s := Q) (fun q => vtx G A q 0 ∈ A)]
      congr 2
      ext q; simp
    have hKc : (K.filter fun k => vtx G A k.1 k.2 ∉ A).card +
        (K.filter fun k => vtx G A k.1 k.2 ∉ Aᶜ).card = K.card := by
      rw [← card_filter_add_card_filter_not (s := K) (fun k => vtx G A k.1 k.2 ∈ A)]
      rw [add_comm]
      congr 2
      ext q; simp
    have hTT := T_le hcub htf hA S (fun p => mem_attach _ _)
    have hSc : S.card = (pairs G A).card := card_attach
    have h1 := hc A
    have h2 := hc Aᶜ
    omega

end PeelingGraph

section Obligations

open scoped Classical

variable (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V}

/-- **L8 (hitting lemma)**, hypothesis-free form (members of size < 2 are simply not required
to be hit). -/
theorem hitting {ι U : Type*} [DecidableEq ι] [DecidableEq U] (F : Finset ι)
    (H : ι → Finset U) :
    ∃ R ⊆ F.biUnion H, (∀ i ∈ F, 2 ≤ (H i).card → (H i ∩ R).Nonempty) ∧
      6 * R.card ≤ 4 * F.card + (F.biUnion H).card := by
  obtain ⟨R, hRU, hcov, hcard⟩ := exists_small_hitting (F.filter fun i => 2 ≤ (H i).card)
    (F.biUnion H) H (fun i hi => subset_biUnion_of_mem H (mem_filter.1 hi).1)
    (fun i hi => (mem_filter.1 hi).2)
  refine ⟨R, hRU, fun i hi h2 => hcov i (mem_filter.2 ⟨hi, h2⟩), ?_⟩
  have := card_filter_le F (fun i => 2 ≤ (H i).card)
  omega

/-- **L9 (chain peeling), graph instantiation.** To be derived from the checked abstract
`IdentifyingCodeEquality.Peeling.peel` (workers/E/Peeling.lean, sha 0834a734…749d9) with
`P` = type-2 pairs with ordered vertices, `E = Sym2 V`, `ed p i = s(v_i, partner v_i)`;
the remaining work is checking `peel`'s hypotheses (matching) and translating its conclusion.
`R W ⊆ Wᶜ` repairs every type-2 collision in `Wᶜ` and every
internal edge of `W` meeting a pair. -/
theorem peeling (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) (hA : IsMaxCut G A) :
    ∃ R : Finset V → Finset V,
      (∀ W, W = A ∨ W = Aᶜ →
        R W ⊆ Wᶜ ∧ (∀ x ∈ R W, ¬IsTwinVertex G x) ∧ (∀ u v, IsType2Pair G A u v → u ∉ W → RepairsPair G A (R W) u v) ∧
        ∀ e ∈ pairEdges G A W, RepairsEdge G (R W) e) ∧
      3 * ((R A).card + (R Aᶜ).card) ≤ 4 * (pairs G A).card + (terminalEdges G A).card := by
  exact peeling_graph hcub htf hA

/-- Item 1 of §6: one twin of every single block (L10a). -/
theorem twin_choice (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3)
    (hA : IsMaxCut G A) :
    ∃ T : Finset V → Finset V, ∀ W, W = A ∨ W = Aᶜ →
      T W ⊆ Wᶜ ∧ (∀ x ∈ T W, IsSingleTwin G x) ∧
      (∀ y y', IsTwin G y y' → ¬InDoubleBlock G y → y ∉ W → y ∈ T W ∨ y' ∈ T W) ∧
      (T W).card ≤ (singlePairs G W).card := by
  have key : ∀ W, W = A ∨ W = Aᶜ → ∀ y y', IsTwin G y y' → ¬InDoubleBlock G y → y ∉ W →
      y' ∉ W ∧ IsSingleTwin G y' := by
    intro W hW y y' h hs hy
    have hside := (twins_good_same_side G hcub hA h.1 h.2).1
    have hadj : ∀ z, G.Adj z y ↔ G.Adj z y' := fun z => by
      rw [G.adj_comm z y, G.adj_comm z y', ← mem_neighborFinset, ← mem_neighborFinset, h.2]
    refine ⟨?_, ⟨y, h.1.symm, h.2.symm⟩, ?_⟩
    · rcases hW with rfl | rfl
      · exact fun h' => hy (hside.2 h')
      · rw [mem_compl, not_not] at hy ⊢; exact hside.1 hy
    · rintro ⟨y0, y0', a, b, hD, hx⟩
      exact hs ⟨y0, y0', a, b, hD, by rw [hadj y0, hadj a]; exact hx⟩
  have key2 : ∀ W, W = A ∨ W = Aᶜ → ∀ y y', IsTwin G y y' → ¬InDoubleBlock G y → y ∉ W →
      y ∉ W ∧ IsSingleTwin G y := fun W hW y y' h hs hy => ⟨hy, ⟨y', h⟩, hs⟩
  refine ⟨fun W => (singlePairs G W).image (fun p => p.out.1), fun W hW => ⟨?_, ?_, ?_,
    card_image_le⟩⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    obtain ⟨y, y', rfl, h, hs, hy⟩ := (mem_filter.1 hp).2
    have hm := Sym2.out_fst_mem s(y, y')
    rw [Sym2.mem_iff] at hm
    rw [mem_compl]
    rcases hm with h' | h' <;> rw [h']
    · exact hy
    · exact (key W hW y y' h hs hy).1
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    obtain ⟨y, y', rfl, h, hs, hy⟩ := (mem_filter.1 hp).2
    have hm := Sym2.out_fst_mem s(y, y')
    rw [Sym2.mem_iff] at hm
    rcases hm with h' | h' <;> rw [h']
    · exact (key2 W hW y y' h hs hy).2
    · exact (key W hW y y' h hs hy).2
  · intro y y' h hs hy
    have hp : s(y, y') ∈ singlePairs G W := mem_filter.2 ⟨mem_univ _, y, y', rfl, h, hs, hy⟩
    have hm := Sym2.out_fst_mem s(y, y')
    rw [Sym2.mem_iff] at hm
    rcases hm with h' | h'
    · exact Or.inl (mem_image.2 ⟨_, hp, h'⟩)
    · exact Or.inr (mem_image.2 ⟨_, hp, h'⟩)

lemma rot3 (p q r : V) : ({p, q, r} : Finset V) = {r, p, q} := by
  ext z; simp only [mem_insert, mem_singleton]; tauto

/-- Local labelling of one double block for side `W` (the per-block content of
`double_labels`; the global statement still needs a choice over blocks and disjointness). -/
theorem double_block_labels_local (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3)
    (htf : G.CliqueFree 3) (hK : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)))
    (hA : IsMaxCut G A) {y y' a b : V} (hD : IsDoubleBlock G y y' a b) (W : Finset V)
    (hW : W = A ∨ W = Aᶜ) :
    ∃ bD cD x a' y'' e, x ∈ W ∧ a' ∈ W ∧ bD ∈ W ∧ y'' ∉ W ∧ cD ∉ W ∧ e ∉ W ∧ ¬G.Adj x y'' ∧
      G.neighborFinset a' = {y'', cD, e} ∧ G.neighborFinset bD = {y'', cD, e} ∧
      G.neighborFinset cD = {x, a', bD} ∧ G.neighborFinset e = {x, a', bD} ∧
      ∀ z, (G.Adj y z ∨ G.Adj a z) → z = x ∨ z = a' ∨ z = bD ∨ z = y'' ∨ z = cD ∨ z = e := by
  obtain ⟨hyy, hab, hya, hyb⟩ := hD
  have hab' : a ≠ b := hab.1
  obtain ⟨c, hc⟩ : (G.neighborFinset y \ {a, b}).Nonempty := by
    have := le_card_sdiff {a, b} (G.neighborFinset y)
    rw [card_neighborFinset_eq_degree, hcub y, card_pair hab'] at this
    exact card_pos.1 (by omega)
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or, mem_neighborFinset] at hc
  obtain ⟨hyc, hca, hcb⟩ := hc
  have hay : G.Adj a y := G.adj_symm hya
  have hay' : G.Adj a y' := G.adj_symm (by
    rw [← mem_neighborFinset, ← hyy.2, mem_neighborFinset]; exact hya)
  obtain ⟨w, hw⟩ : (G.neighborFinset a \ {y, y'}).Nonempty := by
    have := le_card_sdiff {y, y'} (G.neighborFinset a)
    rw [card_neighborFinset_eq_degree, hcub a, card_pair hyy.1] at this
    exact card_pos.1 (by omega)
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or, mem_neighborFinset] at hw
  obtain ⟨haw, hwy, hwy'⟩ := hw
  have hNy := nbr_eq_three G hcub hya hyb hyc hab' (fun h => hca h.symm) (fun h => hcb h.symm)
  have hNa := nbr_eq_three G hcub hay hay' haw hyy.1 (fun h => hwy h.symm)
    (fun h => hwy' h.symm)
  have shape := double_block_shape G hconn htf hcub hK hyy hab hNy hNa
  have hNy' : G.neighborFinset y' = {a, b, c} := hyy.2.symm.trans hNy
  have hNb : G.neighborFinset b = {y, y', w} := hab.2.symm.trans hNa
  obtain ⟨syy, cy, -, -⟩ := twins_good_same_side G hcub hA hyy.1 hyy.2
  obtain ⟨-, ca, -, -⟩ := twins_good_same_side G hcub hA hab.1 hab.2
  have sa := cy a hya
  have sb := cy b hyb
  have sc := cy c hyc
  have swy : w ∈ A ↔ y ∈ A := iff_xx (ca w haw) sa
  have hmem : ∀ x z, (x ∈ W ↔ z ∈ W) ↔ (x ∈ A ↔ z ∈ A) := by
    intro x z
    rcases hW with rfl | rfl
    · exact Iff.rfl
    · simp only [mem_compl]; exact not_iff_not
  have out : ∀ x, ¬(x ∈ A ↔ y ∈ A) → (x ∈ W ↔ y ∉ W) := by
    intro x hx
    constructor
    · intro h h'; exact hx ((hmem x y).1 (iff_of_true h h'))
    · intro h; by_contra h'; exact hx ((hmem x y).1 (iff_of_false h' h))
  have inn : ∀ x, (x ∈ A ↔ y ∈ A) → (x ∈ W ↔ y ∈ W) := fun x hx => (hmem x y).2 hx
  have clos : ∀ z, (G.Adj y z ∨ G.Adj a z) → z = a ∨ z = b ∨ z = c ∨ z = y ∨ z = y' ∨ z = w := by
    intro z hz
    rcases hz with h | h
    · rw [← mem_neighborFinset, hNy] at h
      simp only [mem_insert, mem_singleton] at h
      rcases h with h | h | h <;> simp [h]
    · rw [← mem_neighborFinset, hNa] at h
      simp only [mem_insert, mem_singleton] at h
      rcases h with h | h | h <;> simp [h]
  by_cases hyW : y ∈ W
  · refine ⟨y', a, w, y, c, b, (inn w swy).2 hyW, hyW, (inn y' syy.symm).2 hyW,
      fun h => (out c sc).1 h hyW, fun h => (out a sa).1 h hyW, fun h => (out b sb).1 h hyW,
      shape.2, ?_, ?_, ?_, ?_, fun z hz => by rcases clos z hz with h | h | h | h | h | h <;> simp [h]⟩
    · rw [hNy, rot3]
    · rw [hNy', rot3]
    · rw [hNa, rot3]
    · rw [hNb, rot3]
  · refine ⟨b, y, c, a, w, y', (out c sc).2 hyW, (out a sa).2 hyW, (out b sb).2 hyW,
      fun h => hyW ((inn w swy).1 h), hyW, fun h => hyW ((inn y' syy.symm).1 h),
      fun h => shape.2 (G.adj_symm h), ?_, ?_, ?_, ?_, fun z hz => by rcases clos z hz with h | h | h | h | h | h <;> simp [h]⟩
    · rw [hNa, rot3]
    · rw [hNb, rot3]
    · rw [hNy, rot3]
    · rw [hNy', rot3]

section DoubleLabelsAux

/-- The per-block configuration of `double_labels` (bD, a twins in `W`; cD, e twins outside). -/
def Conf (W : Finset V) (bD cD x a y e : V) : Prop :=
  x ∈ W ∧ a ∈ W ∧ bD ∈ W ∧ y ∉ W ∧ cD ∉ W ∧ e ∉ W ∧ ¬G.Adj x y ∧
    G.neighborFinset a = {y, cD, e} ∧ G.neighborFinset bD = {y, cD, e} ∧
    G.neighborFinset cD = {x, a, bD} ∧ G.neighborFinset e = {x, a, bD}

/-- Normalised configuration: `ι bD < ι a` and `ι cD < ι e`. -/
def RR (ι : V → ℕ) (W : Finset V) (bD cD : V) : Prop :=
  ∃ x a y e, Conf G W bD cD x a y e ∧ ι bD < ι a ∧ ι cD < ι e

variable {G}

lemma conf_swap_ab {W : Finset V} {bD cD x a y e : V} (h : Conf G W bD cD x a y e) :
    Conf G W a cD x bD y e := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨h1, h3, h2, h4, h5, h6, h7, h9, h8, ?_, ?_⟩
  · rw [h10]; ext z; simp only [mem_insert, mem_singleton]; tauto
  · rw [h11]; ext z; simp only [mem_insert, mem_singleton]; tauto

lemma conf_swap_ce {W : Finset V} {bD cD x a y e : V} (h : Conf G W bD cD x a y e) :
    Conf G W bD e x a y cD := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨h1, h2, h3, h4, h6, h5, h7, ?_, ?_, h11, h10⟩
  · rw [h8]; ext z; simp only [mem_insert, mem_singleton]; tauto
  · rw [h9]; ext z; simp only [mem_insert, mem_singleton]; tauto

lemma conf_ne (hcub : G.IsRegularOfDegree 3) {W : Finset V} {bD cD x a y e : V}
    (h : Conf G W bD cD x a y e) :
    x ≠ a ∧ x ≠ bD ∧ a ≠ bD ∧ y ≠ cD ∧ y ≠ e ∧ cD ≠ e := by
  obtain ⟨-, -, -, -, -, -, -, h8, -, h10, -⟩ := h
  have c1 := G.card_neighborFinset_eq_degree cD
  rw [hcub cD, h10] at c1
  have c2 := G.card_neighborFinset_eq_degree a
  rw [hcub a, h8] at c2
  obtain ⟨p1, p2, p3⟩ := distinct_of_card3 c1
  obtain ⟨q1, q2, q3⟩ := distinct_of_card3 c2
  exact ⟨p1, p2, p3, q1, q2, q3⟩

lemma twin_unique (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3)
    (hK : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) {p q r : V}
    (hpq : p ≠ q) (hpr : p ≠ r) (hq : G.neighborFinset p = G.neighborFinset q)
    (hr : G.neighborFinset p = G.neighborFinset r) : q = r := by
  by_contra h
  exact no_three_twins G hconn hcub hK ⟨hpq, hq⟩ ⟨hpr, hr⟩ ⟨h, hq.symm.trans hr⟩

/-- Same `bD` forces the same `cD`. -/
lemma RR_unique_c (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3)
    (hK : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) {ι : V → ℕ}
    (hι : Function.Injective ι) {W : Finset V} {bD c1 c2 : V}
    (h1 : RR G ι W bD c1) (h2 : RR G ι W bD c2) : c1 = c2 := by
  obtain ⟨x1, a1, y1, e1, C1, hb1, hc1⟩ := h1
  obtain ⟨x2, a2, y2, e2, C2, hb2, hc2⟩ := h2
  obtain ⟨hxa1, hxb1, hab1, hyc1, hye1, hce1⟩ := conf_ne hcub C1
  obtain ⟨-, -, hab2, hyc2, hye2, hce2⟩ := conf_ne hcub C2
  obtain ⟨-, -, -, -, -, -, n1, Na1, Nb1, Nc1, Ne1⟩ := C1
  obtain ⟨-, -, -, -, -, -, -, Na2, Nb2, Nc2, Ne2⟩ := C2
  have ha : a1 = a2 := twin_unique hconn hcub hK hab1.symm hab2.symm (Nb1.trans Na1.symm)
    (Nb2.trans Na2.symm)
  subst ha
  have xx : ({x1, a1, bD} : Finset V) = {x2, a1, bD} → x1 = x2 := by
    intro h
    have : x1 ∈ ({x2, a1, bD} : Finset V) := by rw [← h]; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact h
    · exact absurd h hxa1
    · exact absurd h hxb1
  have hadj : ∀ t, G.neighborFinset t = {x2, a1, bD} → t = y1 → x1 = x2 → False := by
    intro t ht h1 h2
    have : x2 ∈ G.neighborFinset t := by rw [ht]; simp
    rw [mem_neighborFinset] at this
    exact n1 (by rw [h2, ← h1]; exact this.symm)
  have E : ({y1, c1, e1} : Finset V) = {y2, c2, e2} := Na1.symm.trans Na2
  have m1 : c1 ∈ ({y2, c2, e2} : Finset V) := by rw [← E]; simp
  have m2 : c2 ∈ ({y1, c1, e1} : Finset V) := by rw [E]; simp
  have m3 : y1 ∈ ({y2, c2, e2} : Finset V) := by rw [← E]; simp
  have m4 : e1 ∈ ({y2, c2, e2} : Finset V) := by rw [← E]; simp
  simp only [mem_insert, mem_singleton] at m1 m2 m3 m4
  rcases m1 with h | h | h
  · rcases m3 with k | k | k
    · exact absurd (k.trans h.symm) hyc1
    · rcases m4 with l | l | l
      · exact absurd (h.trans l.symm) hce1
      · exact absurd (k.trans l.symm) hye1
      · exact (hadj c2 Nc2 k.symm
          (xx (Ne1.symm.trans (by rw [l]; exact Ne2)))).elim
    · rcases m4 with l | l | l
      · exact absurd (h.trans l.symm) hce1
      · exact (hadj e2 Ne2 k.symm
          (xx (Ne1.symm.trans (by rw [l]; exact Nc2)))).elim
      · exact absurd (k.trans l.symm) hye1
  · exact h
  · have hx : x1 = x2 := xx (Nc1.symm.trans (by rw [h]; exact Ne2))
    rcases m2 with l | l | l
    · exact (hadj c2 Nc2 l hx).elim
    · exact l.symm
    · rw [h, ← l] at hc1; omega

/-- Same `cD` forces the same `bD`. -/
lemma RR_unique_b (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3)
    (hK : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) {ι : V → ℕ}
    (hι : Function.Injective ι) {W : Finset V} {b1 b2 c : V}
    (h1 : RR G ι W b1 c) (h2 : RR G ι W b2 c) : b1 = b2 := by
  obtain ⟨x1, a1, y1, e1, C1, hb1, -⟩ := h1
  obtain ⟨x2, a2, y2, e2, C2, hb2, -⟩ := h2
  obtain ⟨-, -, -, -, -, hce1⟩ := conf_ne hcub C1
  obtain ⟨-, -, hab2, -, -, hce2⟩ := conf_ne hcub C2
  obtain ⟨-, -, -, -, -, -, n1, Na1, Nb1, Nc1, Ne1⟩ := C1
  obtain ⟨-, -, -, -, -, -, -, Na2, Nb2, Nc2, Ne2⟩ := C2
  have he : e1 = e2 :=
    twin_unique hconn hcub hK hce1 hce2 (Nc1.trans Ne1.symm) (Nc2.trans Ne2.symm)
  subst he
  have hb2m : b2 ∈ ({x1, a1, b1} : Finset V) := by rw [← Nc1, Nc2]; simp
  have ha2m : a2 ∈ ({x1, a1, b1} : Finset V) := by rw [← Nc1, Nc2]; simp
  have bad : ∀ t, (t = a1 ∨ t = b1) → G.neighborFinset x1 = G.neighborFinset t → False := by
    intro t ht hN
    have : y1 ∈ G.neighborFinset t := by
      rcases ht with rfl | rfl
      · rw [Na1]; simp
      · rw [Nb1]; simp
    rw [← hN, mem_neighborFinset] at this
    exact n1 this
  simp only [mem_insert, mem_singleton] at hb2m ha2m
  by_contra hne
  rcases hb2m with h | h | h
  · rcases ha2m with h' | h' | h'
    · exact hab2 (h'.trans h.symm)
    · exact bad a1 (Or.inl rfl) (by rw [← h, ← h']; exact Nb2.trans Na2.symm)
    · exact bad b1 (Or.inr rfl) (by rw [← h, ← h']; exact Nb2.trans Na2.symm)
  · rcases ha2m with h' | h' | h'
    · exact bad a1 (Or.inl rfl) (by rw [← h', ← h]; exact Na2.trans Nb2.symm)
    · exact hab2 (h'.trans h.symm)
    · rw [h, h'] at hb2; omega
  · exact hne h.symm

/-- The larger twin `a` of a normalised block is not itself a normalised `bD`. -/
lemma not_a_in_b (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3)
    (hK : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) {ι : V → ℕ}
    (hι : Function.Injective ι) {W : Finset V} {bD cD x a y e : V}
    (h : Conf G W bD cD x a y e) (hba : ι bD < ι a) : ¬∃ c2, RR G ι W a c2 := by
  rintro ⟨c2, x2, a2, y2, e2, h2, hlt, -⟩
  obtain ⟨-, -, hab, -⟩ := conf_ne hcub h
  obtain ⟨-, -, hab2, -⟩ := conf_ne hcub h2
  obtain ⟨-, -, -, -, -, -, -, h8, h9, -, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, g8, g9, -, -⟩ := h2
  have := twin_unique hconn hcub hK hab hab2.symm (h8.trans h9.symm) (g9.trans g8.symm)
  rw [← this] at hlt
  omega

/-- The larger twin `e` of a normalised block is not itself a normalised `cD`. -/
lemma not_e_in_c (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3)
    (hK : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) {ι : V → ℕ}
    (hι : Function.Injective ι) {W : Finset V} {bD cD x a y e : V}
    (h : Conf G W bD cD x a y e) (hce : ι cD < ι e) : ¬∃ b2, RR G ι W b2 e := by
  rintro ⟨b2, x2, a2, y2, e2, h2, -, hlt⟩
  obtain ⟨-, -, -, -, -, hce'⟩ := conf_ne hcub h
  obtain ⟨-, -, -, -, -, hee2⟩ := conf_ne hcub h2
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, h11⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, g10, g11⟩ := h2
  have := twin_unique hconn hcub hK hce'.symm hee2 (h11.trans h10.symm) (g10.trans g11.symm)
  rw [← this] at hlt
  omega

/-- Every configuration has a normalised form with `bD ∈ {bD, a}` and `cD ∈ {cD, e}`. -/
lemma exists_RR_of_conf (hcub : G.IsRegularOfDegree 3) {ι : V → ℕ} (hι : Function.Injective ι)
    {W : Finset V} {bD cD x a y e : V} (h : Conf G W bD cD x a y e) :
    ∃ b2 c2, RR G ι W b2 c2 ∧ (b2 = bD ∨ b2 = a) ∧ (c2 = cD ∨ c2 = e) := by
  obtain ⟨-, -, hab, -, -, hce⟩ := conf_ne hcub h
  have l1 : ¬ι bD < ι a → ι a < ι bD := fun n =>
    lt_of_le_of_ne (not_lt.1 n) (fun h' => hab (hι h'))
  have l2 : ¬ι cD < ι e → ι e < ι cD := fun n =>
    lt_of_le_of_ne (not_lt.1 n) (fun h' => hce (hι h').symm)
  by_cases h1 : ι bD < ι a <;> by_cases h2 : ι cD < ι e
  · exact ⟨bD, cD, ⟨x, a, y, e, h, h1, h2⟩, Or.inl rfl, Or.inl rfl⟩
  · exact ⟨bD, e, ⟨x, a, y, cD, conf_swap_ce h, h1, l2 h2⟩, Or.inl rfl, Or.inr rfl⟩
  · exact ⟨a, cD, ⟨x, bD, y, e, conf_swap_ab h, l1 h1, h2⟩, Or.inr rfl, Or.inl rfl⟩
  · exact ⟨a, e, ⟨x, bD, y, cD, conf_swap_ce (conf_swap_ab h), l1 h1, l2 h2⟩, Or.inr rfl,
      Or.inr rfl⟩
/-- Coverage of twins outside `W` in double blocks. -/
lemma coverage (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3)
    (hK : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) {A : Finset V}
    (hA : IsMaxCut G A) {ι : V → ℕ} (hι : Function.Injective ι) (W : Finset V)
    (hW : W = A ∨ W = Aᶜ) (u v : V) (huv : IsTwin G u v) (hu : u ∉ W)
    (hd : InDoubleBlock G u) : (∃ b, RR G ι W b u) ∨ (∃ b, RR G ι W b v) := by
  obtain ⟨y, y', a, b, hD, hadj⟩ := hd
  obtain ⟨bD, cD, x, a', y'', e, hx, ha, hb, hy, hc, he, hxy, h8, h9, h10, h11, hcl⟩ :=
    double_block_labels_local G hconn hcub htf hK hA hD W hW
  have hconf : Conf G W bD cD x a' y'' e := ⟨hx, ha, hb, hy, hc, he, hxy, h8, h9, h10, h11⟩
  obtain ⟨-, -, -, -, -, hce⟩ := conf_ne hcub hconf
  have hz : u = x ∨ u = a' ∨ u = bD ∨ u = y'' ∨ u = cD ∨ u = e :=
    hcl u hadj
  obtain ⟨b2, c2, hRR, -, hc2⟩ := exists_RR_of_conf hcub hι hconf
  rcases hz with h | h | h | h | h | h
  · exact absurd (h ▸ hx) hu
  · exact absurd (h ▸ ha) hu
  · exact absurd (h ▸ hb) hu
  · exfalso
    have h1 : v ∈ G.neighborFinset a' := by
      have : a' ∈ G.neighborFinset u := by
        rw [mem_neighborFinset, h, G.adj_comm, ← mem_neighborFinset, h8]; simp
      rw [huv.2] at this
      exact (G.mem_neighborFinset _ _).2 (G.adj_symm ((G.mem_neighborFinset _ _).1 this))
    rw [h8] at h1
    have hx' : x ∈ G.neighborFinset v := by
      simp only [mem_insert, mem_singleton] at h1
      rcases h1 with h1 | h1 | h1
      · exact absurd (h.trans h1.symm) huv.1
      · rw [h1, h10]; simp
      · rw [h1, h11]; simp
    rw [← huv.2, mem_neighborFinset, h] at hx'
    exact hxy (G.adj_symm hx')
  · have hve : e = v := twin_unique hconn hcub hK hce (by rw [← h]; exact huv.1)
      (h10.trans h11.symm) (by rw [← h]; exact huv.2)
    rcases hc2 with hc2 | hc2 <;> rw [hc2] at hRR
    · exact Or.inl ⟨b2, by rw [h]; exact hRR⟩
    · exact Or.inr ⟨b2, by rw [← hve]; exact hRR⟩
  · have hve : cD = v := twin_unique hconn hcub hK hce.symm (by rw [← h]; exact huv.1)
      (h11.trans h10.symm) (by rw [← h]; exact huv.2)
    rcases hc2 with hc2 | hc2 <;> rw [hc2] at hRR
    · exact Or.inr ⟨b2, by rw [← hve]; exact hRR⟩
    · exact Or.inl ⟨b2, by rw [h]; exact hRR⟩

lemma card_eq (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3)
    (hK : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) {ι : V → ℕ}
    (hι : Function.Injective ι) (W : Finset V) :
    (univ.filter fun cD => ∃ bD, RR G ι W bD cD).card =
      (univ.filter fun bD => ∃ cD, RR G ι W bD cD).card := by
  let g : V → V := fun c => if h : ∃ b, RR G ι W b c then h.choose else c
  have hg : ∀ c, (∃ b, RR G ι W b c) → RR G ι W (g c) c := fun c hc => by
    simp only [g, dif_pos hc]; exact hc.choose_spec
  apply Finset.card_bij (fun c _ => g c)
  · intro c hc
    have hc' := (mem_filter.1 hc).2
    exact mem_filter.2 ⟨mem_univ _, c, hg c hc'⟩
  · intro c1 hc1 c2 hc2 h
    have h1 := hg c1 (mem_filter.1 hc1).2
    have h2 := hg c2 (mem_filter.1 hc2).2
    rw [h] at h1
    exact RR_unique_c hconn hcub hK hι h1 h2
  · intro b hb
    obtain ⟨c, hc⟩ := (mem_filter.1 hb).2
    refine ⟨c, mem_filter.2 ⟨mem_univ _, b, hc⟩, ?_⟩
    exact RR_unique_b hconn hcub hK hι (hg c ⟨b, hc⟩) hc

end DoubleLabelsAux

/-- Double-block labelling (L6d, L10b): for side `W`, `c W ⊆ Wᶜ` holds one `c_D` and
`b W ⊆ W` one `b_D` per double block, in the configuration `x, a, b_D ∈ W`, `y, c_D, e ∈ Wᶜ`,
`N(a) = N(b_D) = {y, c_D, e}`, `N(c_D) = N(e) = {x, a, b_D}`, `x ≁ y`. -/
theorem double_labels (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3)
    (htf : G.CliqueFree 3) (hK : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)))
    (hA : IsMaxCut G A) :
    ∃ c b : Finset V → Finset V, ∀ W, W = A ∨ W = Aᶜ →
      b W ⊆ W ∧ c W ⊆ Wᶜ ∧ (c W).card = (b W).card ∧
      (∀ u v, IsTwin G u v → u ∉ W → InDoubleBlock G u → u ∈ c W ∨ v ∈ c W) ∧
      ∀ bD ∈ b W, ∃ cD ∈ c W, ∃ x a y e, x ∈ W ∧ a ∈ W ∧ a ∉ b W ∧ y ∉ W ∧ e ∉ W ∧
        e ∉ c W ∧ ¬G.Adj x y ∧
        G.neighborFinset a = {y, cD, e} ∧ G.neighborFinset bD = {y, cD, e} ∧
        G.neighborFinset cD = {x, a, bD} ∧ G.neighborFinset e = {x, a, bD} := by
  let ι : V → ℕ := fun v => (Fintype.equivFin V v : ℕ)
  have hι : Function.Injective ι :=
    Fin.val_injective.comp (Fintype.equivFin V).injective
  refine ⟨fun W => univ.filter fun cD => ∃ bD, RR G ι W bD cD,
    fun W => univ.filter fun bD => ∃ cD, RR G ι W bD cD, fun W hW => ?_⟩
  refine ⟨?_, ?_, card_eq hconn hcub hK hι W, ?_, ?_⟩
  · intro bD hb
    obtain ⟨cD, x, a, y, e, hc, -⟩ := (mem_filter.1 hb).2
    exact hc.2.2.1
  · intro cD hc
    obtain ⟨bD, x, a, y, e, hc, -⟩ := (mem_filter.1 hc).2
    exact mem_compl.2 hc.2.2.2.2.1
  · intro u v huv hu hd
    rcases coverage hconn hcub htf hK hA hι W hW u v huv hu hd with h | h
    · exact Or.inl (mem_filter.2 ⟨mem_univ _, h⟩)
    · exact Or.inr (mem_filter.2 ⟨mem_univ _, h⟩)
  · intro bD hb
    obtain ⟨cD, x, a, y, e, hc, hba, hce⟩ := (mem_filter.1 hb).2
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hc
    refine ⟨cD, mem_filter.2 ⟨mem_univ _, bD, x, a, y, e,
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, hba, hce⟩, x, a, y, e, h1, h2, ?_, h4, h6,
      ?_, h7, h8, h9, h10, h11⟩
    · intro hab
      exact not_a_in_b hconn hcub hK hι ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hba
        (mem_filter.1 hab).2
    · intro hec
      exact not_e_in_c hconn hcub hK hι ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hce
        (mem_filter.1 hec).2

/-- Item 3 adds no twin: a repairer is a good vertex adjacent to an end of a remaining edge;
twins' neighbours are ports, and a port with an internal edge is a bad port (excluded).
Together with `twin_choice` (single twins only), `peeling` (no twins) and `double_labels`
(`e ∉ c W`), this gives `e ∉ K_W`, required by L10b in `codes_identifying`. -/
theorem repairers_not_twin (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3)
    (hA : IsMaxCut G A) (W : Finset V) (hW : W = A ∨ W = Aᶜ) :
    ∀ e ∈ remEdges G A W, ∀ z ∈ repairers G A W e, ¬IsTwinVertex G z := by
  intro e he z hz hzt
  obtain ⟨z', hzz'⟩ := hzt
  induction e using Sym2.ind with
  | h p q =>
    have he' := mem_filter.1 he
    have hadj : G.Adj p q := by simpa using he'.1
    have hpW := (he'.2 p (Sym2.mem_mk_left p q)).1
    have hqW := (he'.2 q (Sym2.mem_mk_right p q)).1
    obtain ⟨-, -, -, x, hxe, hzx⟩ := mem_filter.1 hz
    have hbp := (he'.2 x hxe).2.2
    obtain ⟨o, hxo, hoW, hxW⟩ : ∃ o, G.Adj x o ∧ o ∈ W ∧ x ∈ W := by
      rcases Sym2.mem_iff.1 hxe with h | h <;> rw [h]
      · exact ⟨q, hadj, hqW, hpW⟩
      · exact ⟨p, hadj.symm, hpW, hqW⟩
    apply hbp
    refine ⟨⟨z, z', hzz', hzx⟩, fun hg => ?_⟩
    have hside : o ∈ A ↔ x ∈ A := by
      rcases hW with rfl | rfl
      · exact iff_of_true hoW hxW
      · rw [mem_compl] at hoW hxW
        exact iff_of_false hoW hxW
    exact (filter_eq_empty_iff.1 hg) ((mem_neighborFinset _ _ _).2 hxo) hside

variable (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3)
  (hK : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) (hA : IsMaxCut G A)

/-- Item 3 of §6: L8 applied to the remaining edges of `W`. -/
noncomputable def item3 (W : Finset V) : Finset V :=
  Classical.choose (hitting (remEdges G A W) (repairers G A W))

/-- `R_W = item1 ∪ item2 ∪ item3`. -/
noncomputable def RW (W : Finset V) : Finset V :=
  Classical.choose (twin_choice G hcub htf hA) W ∪
    Classical.choose (peeling G hcub htf hA) W ∪ item3 G (A := A) W

/-- `C_W = (W ∪ R_W ∪ {c_D}) \ {b_D}`. -/
noncomputable def CW (W : Finset V) : Finset V :=
  (W ∪ RW G hcub htf hA W ∪ Classical.choose (double_labels G hconn hcub htf hK hA) W) \
    Classical.choose (Classical.choose_spec (double_labels G hconn hcub htf hK hA)) W

/-- `|C_W| ≤ |W| + |R_W|` (each added `c_D` is offset by the removed `b_D`). -/
theorem card_code_le (W : Finset V) (hW : W = A ∨ W = Aᶜ) :
    (CW G hconn hcub htf hK hA W).card ≤ W.card + (RW G hcub htf hA W).card := by
  -- proof by Worker A (workers/A/AssemblyCardCode.lean)
  obtain ⟨hb, -, hcb, -, -⟩ := Classical.choose_spec
    (Classical.choose_spec (double_labels G hconn hcub htf hK hA)) W hW
  unfold CW
  have hbX : Classical.choose (Classical.choose_spec (double_labels G hconn hcub htf hK hA)) W ⊆
      W ∪ RW G hcub htf hA W ∪ Classical.choose (double_labels G hconn hcub htf hK hA) W :=
    hb.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have h0 := Finset.card_sdiff_add_card_eq_card hbX
  have h1 := Finset.card_union_le (W ∪ RW G hcub htf hA W)
    (Classical.choose (double_labels G hconn hcub htf hK hA) W)
  have h2 := Finset.card_union_le W (RW G hcub htf hA W)
  omega

/-- **L11b (capacity)**: `α ≤ 2`. -/
theorem alloc_le_two (v : V) : alloc G A v ≤ 2 := by
  unfold alloc
  split_ifs <;> omega

end Obligations
end IdentifyingCodeEquality
