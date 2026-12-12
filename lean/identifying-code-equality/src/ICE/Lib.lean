import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Library for the identifying-code equality problem (integration, L2, 2026-12-12 CET)

Part 1: verbatim `workers/L1/Squares.lean` (sha256 b2fe46e6…; contains Structure.lean and MaxCut.lean).
Part 2: `workers/L2/CodeLemmas.lean` (single copy of `closedNbhd`, `IsIdentifyingCode`), max-cut
corollaries and L10a `single_block_repair`.
Part 3: verbatim `workers/A/Hitting.lean` (sha256 4954e407…).
Part 4: verbatim `workers/E/K33.lean` (sha256 f799810b…), duplicate definitions removed.
Part 5: verbatim `workers/A/Twins.lean` (sha256 259b269e…).
Imports merged; line endings normalised; `#print` lines collected at the end.
-/


/-!
Maximum-cut facts for cubic graphs (Lean specialist L1, 2026-12-12 CET).
-/

namespace IdentifyingCodeEquality

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of edges with exactly one endpoint in `A` (each counted once, as the pair
`(x, y)` with `x ∈ A`, `y ∉ A`). -/
def cutSize (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : ℕ :=
  ∑ x, ∑ y, if G.Adj x y ∧ x ∈ A ∧ y ∉ A then 1 else 0

/-- `A` is a maximum cut. -/
def IsMaxCut (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Prop :=
  ∀ A', cutSize G A' ≤ cutSize G A

theorem exists_max_cut (G : SimpleGraph V) [DecidableRel G.Adj] : ∃ A, IsMaxCut G A := by
  obtain ⟨A, -, hA⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V)) (cutSize G)
    ⟨∅, mem_univ _⟩
  exact ⟨A, fun A' => hA A' (mem_univ _)⟩

/-- Sign of the pair `(x, y)` for the flip computation: `+1` on the same side, `-1` across. -/
def sgn (A : Finset V) (x y : V) : ℤ := if (x ∈ A ↔ y ∈ A) then 1 else -1

/-- Twice the cut, as a symmetric double sum. -/
def cut2 (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : ℤ :=
  ∑ x, ∑ y, if G.Adj x y ∧ ¬(x ∈ A ↔ y ∈ A) then 1 else 0

lemma cut2_eq (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    cut2 G A = 2 * (cutSize G A : ℤ) := by
  have h1 : cut2 G A = (∑ x, ∑ y, if G.Adj x y ∧ x ∈ A ∧ y ∉ A then (1 : ℤ) else 0) +
      ∑ x, ∑ y, if G.Adj y x ∧ y ∈ A ∧ x ∉ A then (1 : ℤ) else 0 := by
    unfold cut2
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases h1 : G.Adj x y <;> by_cases h2 : x ∈ A <;> by_cases h3 : y ∈ A <;>
      simp [h1, h2, h3, G.adj_comm y x]
  rw [h1, Finset.sum_comm (f := fun x y => if G.Adj y x ∧ y ∈ A ∧ x ∉ A then (1 : ℤ) else 0)]
  unfold cutSize
  push_cast
  ring

lemma cut2_flip (G : SimpleGraph V) [DecidableRel G.Adj] (A S : Finset V) :
    cut2 G (symmDiff A S) - cut2 G A =
      2 * ∑ x ∈ S, ∑ y, if G.Adj x y ∧ y ∉ S then sgn A x y else 0 := by
  have h1 : cut2 G (symmDiff A S) - cut2 G A =
      (∑ x, ∑ y, if G.Adj x y ∧ x ∈ S ∧ y ∉ S then sgn A x y else 0) +
      ∑ x, ∑ y, if G.Adj y x ∧ y ∈ S ∧ x ∉ S then sgn A y x else 0 := by
    unfold cut2
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases h1 : G.Adj x y <;> by_cases h2 : x ∈ A <;> by_cases h3 : y ∈ A <;>
      by_cases h4 : x ∈ S <;> by_cases h5 : y ∈ S <;>
      simp [h1, h2, h3, h4, h5, G.adj_comm y x, sgn, mem_symmDiff]
  rw [h1, Finset.sum_comm (f := fun x y => if G.Adj y x ∧ y ∈ S ∧ x ∉ S then sgn A y x else 0),
    ← two_mul]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ S)]
  simp only [Finset.filter_mem_eq_inter, univ_inter]
  have h0 : ∑ x ∈ univ.filter (· ∉ S),
      (∑ y, if G.Adj x y ∧ x ∈ S ∧ y ∉ S then sgn A x y else 0) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    simp only [mem_filter] at hx
    simp [hx.2]
  rw [h0, add_zero]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y _ => ?_
  simp [hx]

lemma row_eq (G : SimpleGraph V) [DecidableRel G.Adj] (A S : Finset V) (x : V) :
    (∑ y, if G.Adj x y ∧ y ∉ S then sgn A x y else 0) =
      (∑ y, if G.Adj x y then sgn A x y else 0) -
        ∑ y ∈ S, if G.Adj x y then sgn A x y else 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ S)]
  rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ S)
    (fun y => if G.Adj x y then sgn A x y else 0)]
  simp only [Finset.filter_mem_eq_inter, univ_inter]
  have h0 : ∑ y ∈ S, (if G.Adj x y ∧ y ∉ S then sgn A x y else 0) = 0 :=
    sum_eq_zero fun y hy => by simp [hy]
  rw [h0]
  have h2 : ∑ y ∈ univ.filter (· ∉ S), (if G.Adj x y ∧ y ∉ S then sgn A x y else 0) =
      ∑ y ∈ univ.filter (· ∉ S), (if G.Adj x y then sgn A x y else 0) :=
    sum_congr rfl fun y hy => by simp only [mem_filter] at hy; simp [hy.2]
  rw [h2]
  ring

/-- Number of neighbours of `x` on its own side of `A`. -/
def sameCount (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (x : V) : ℕ :=
  ((G.neighborFinset x).filter fun y => y ∈ A ↔ x ∈ A).card

lemma deg_sum (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : G.IsRegularOfDegree 3)
    (A : Finset V) (x : V) :
    (∑ y, if G.Adj x y then sgn A x y else 0) = 2 * (sameCount G A x : ℤ) - 3 := by
  have h : ∀ y, (if G.Adj x y then sgn A x y else 0) =
      2 * (if G.Adj x y ∧ (y ∈ A ↔ x ∈ A) then (1 : ℤ) else 0) -
        (if G.Adj x y then (1 : ℤ) else 0) := by
    intro y
    by_cases h1 : G.Adj x y <;> by_cases h2 : x ∈ A <;> by_cases h3 : y ∈ A <;>
      simp [h1, h2, h3, sgn]
  simp only [h]
  rw [sum_sub_distrib, ← mul_sum, Finset.sum_boole, Finset.sum_boole]
  have h3 : ((univ.filter fun y => G.Adj x y).card : ℤ) = 3 := by
    rw [← neighborFinset_eq_filter, card_neighborFinset_eq_degree, hcub x]; rfl
  have h4 : (univ.filter fun y => G.Adj x y ∧ (y ∈ A ↔ x ∈ A)) =
      (G.neighborFinset x).filter fun y => y ∈ A ↔ x ∈ A := by
    rw [neighborFinset_eq_filter, filter_filter]
  rw [h3, h4]
  rfl

/-- In a maximum cut of a cubic graph, every vertex has at most one neighbour on its own side. -/
theorem card_internal_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) {A : Finset V} (hA : IsMaxCut G A) (v : V) :
    ((G.neighborFinset v).filter fun y => y ∈ A ↔ v ∈ A).card ≤ 1 := by
  have hmax := hA (symmDiff A {v})
  have hflip := cut2_flip G A {v}
  rw [cut2_eq, cut2_eq, sum_singleton, row_eq, deg_sum G hcub, sum_singleton] at hflip
  simp only [G.irrefl, if_false, sub_zero] at hflip
  have : (cutSize G (symmDiff A {v}) : ℤ) ≤ cutSize G A := by exact_mod_cast hmax
  unfold sameCount at hflip
  omega

/-- In a maximum cut of a triangle-free cubic graph, a vertex with an own-side neighbour has a
cross neighbour with no own-side neighbour. -/
theorem bad_has_good_cross_neighbour (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) {A : Finset V} (hA : IsMaxCut G A)
    (v v' : V) (hvv' : G.Adj v v') (hv' : v' ∈ A ↔ v ∈ A) :
    ∃ u, G.Adj v u ∧ ¬(u ∈ A ↔ v ∈ A) ∧
      (G.neighborFinset u).filter (fun y => y ∈ A ↔ u ∈ A) = ∅ := by
  by_contra hcon
  have hsame : ∀ x, 1 ≤ sameCount G A x → sameCount G A x = 1 := fun x hx =>
    le_antisymm (card_internal_le_one G hcub hA x) hx
  have hv1 : sameCount G A v = 1 :=
    hsame v (card_pos.2 ⟨v', mem_filter.2 ⟨(mem_neighborFinset _ _ _).2 hvv', hv'⟩⟩)
  have hN : ∀ x, (G.neighborFinset x).card = 3 := fun x => by
    rw [card_neighborFinset_eq_degree, hcub x]
  have hC2 : ((G.neighborFinset v).filter fun y => ¬(y ∈ A ↔ v ∈ A)).card = 2 := by
    have := card_filter_add_card_filter_not (s := G.neighborFinset v)
      (fun y => y ∈ A ↔ v ∈ A)
    unfold sameCount at hv1
    rw [hN v, hv1] at this
    omega
  obtain ⟨u, w, huw, hC⟩ := card_eq_two.1 hC2
  have hu : u ∈ (G.neighborFinset v).filter fun y => ¬(y ∈ A ↔ v ∈ A) := by rw [hC]; simp
  have hw : w ∈ (G.neighborFinset v).filter fun y => ¬(y ∈ A ↔ v ∈ A) := by rw [hC]; simp
  simp only [mem_filter, mem_neighborFinset] at hu hw
  have hu1 : sameCount G A u = 1 :=
    hsame u (card_pos.2 (nonempty_iff_ne_empty.2 fun h => hcon ⟨u, hu.1, hu.2, h⟩))
  have hw1 : sameCount G A w = 1 :=
    hsame w (card_pos.2 (nonempty_iff_ne_empty.2 fun h => hcon ⟨w, hw.1, hw.2, h⟩))
  have hnuw : ¬G.Adj u w := fun h =>
    htf {v, u, w} (is3Clique_triple_iff.2 ⟨hu.1, hw.1, h⟩)
  have hvu : v ≠ u := G.ne_of_adj hu.1
  have hvw : v ≠ w := G.ne_of_adj hw.1
  have hmax : (cutSize G (symmDiff A {v, u, w}) : ℤ) ≤ cutSize G A := by
    exact_mod_cast hA _
  have hflip := cut2_flip G A {v, u, w}
  rw [cut2_eq, cut2_eq] at hflip
  have hvS : v ∉ ({u, w} : Finset V) := by simp [hvu, hvw]
  have huS : u ∉ ({w} : Finset V) := by simp [huw]
  simp only [row_eq, deg_sum G hcub, sum_insert hvS, sum_insert huS, sum_singleton, hv1, hu1,
    hw1] at hflip
  have hu2 := hu.2
  have hw2 := hw.2
  by_cases hvA : v ∈ A <;> simp only [hvA, iff_true, iff_false, not_not] at hu2 hw2 <;>
    simp [sgn, hvA, hu2, hw2, hu.1, hw.1, G.adj_comm u v, G.adj_comm w v, hnuw,
      G.adj_comm w u] at hflip <;> linarith


/-! ## Section 1 flip facts (follow-up brief) -/

/-- `x` has no neighbour on its own side. -/
def IsGood (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (x : V) : Prop :=
  (G.neighborFinset x).filter (fun y => y ∈ A ↔ x ∈ A) = ∅

lemma flip_formula (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : G.IsRegularOfDegree 3)
    (A S : Finset V) :
    2 * (cutSize G (symmDiff A S) : ℤ) - 2 * cutSize G A =
      2 * ∑ x ∈ S, ((2 * (sameCount G A x : ℤ) - 3) -
        ∑ y ∈ S, if G.Adj x y then sgn A x y else 0) := by
  rw [← cut2_eq, ← cut2_eq, cut2_flip]
  simp only [row_eq, deg_sum G hcub]

lemma isMaxCut_of_eq (G : SimpleGraph V) [DecidableRel G.Adj] {A A' : Finset V}
    (hA : IsMaxCut G A) (h : cutSize G A' = cutSize G A) : IsMaxCut G A' :=
  fun B => h ▸ hA B

lemma same_of_bad (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : G.IsRegularOfDegree 3)
    {A : Finset V} (hA : IsMaxCut G A) {x : V} (h : ¬IsGood G A x) : sameCount G A x = 1 :=
  le_antisymm (card_internal_le_one G hcub hA x) (card_pos.2 (nonempty_iff_ne_empty.2 h))

lemma same_of_good (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V} {x : V}
    (h : IsGood G A x) : sameCount G A x = 0 := by
  unfold sameCount; unfold IsGood at h; rw [h]; rfl

lemma not_two_own (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : G.IsRegularOfDegree 3)
    {A : Finset V} (hA : IsMaxCut G A) {x a b : V} (hab : a ≠ b) (ha : G.Adj x a)
    (hb : G.Adj x b) (ha' : a ∈ A ↔ x ∈ A) (hb' : b ∈ A ↔ x ∈ A) : False := by
  have h1 := card_internal_le_one G hcub hA x
  have h2 : ({a, b} : Finset V) ⊆ (G.neighborFinset x).filter fun y => y ∈ A ↔ x ∈ A := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl <;> simp [*]
  have h3 := card_le_card h2
  rw [card_pair hab] at h3
  omega

lemma not_triangle {G : SimpleGraph V} (htf : G.CliqueFree 3) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False :=
  htf {a, b, c} (is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)

/-- 1. Open twins lie on the same side, are good, and their common neighbours are across. -/
theorem twins_good_same_side (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) {A : Finset V} (hA : IsMaxCut G A) {u v : V} (huv : u ≠ v)
    (hN : G.neighborFinset u = G.neighborFinset v) :
    (u ∈ A ↔ v ∈ A) ∧ (∀ x, G.Adj u x → ¬(x ∈ A ↔ u ∈ A)) ∧ IsGood G A u ∧ IsGood G A v := by
  have hadj : ∀ x, G.Adj u x ↔ G.Adj v x := fun x => by
    rw [← mem_neighborFinset, hN, mem_neighborFinset]
  have hside : u ∈ A ↔ v ∈ A := by
    by_contra h
    have h1 := card_internal_le_one G hcub hA u
    have h2 := card_internal_le_one G hcub hA v
    have h3 := card_filter_add_card_filter_not (s := G.neighborFinset u)
      (fun y => y ∈ A ↔ u ∈ A)
    have h4 : (G.neighborFinset u).filter (fun y => ¬(y ∈ A ↔ u ∈ A)) =
        (G.neighborFinset v).filter (fun y => y ∈ A ↔ v ∈ A) := by
      rw [hN]; exact filter_congr fun y _ => by tauto
    rw [h4, card_neighborFinset_eq_degree, hcub u] at h3
    omega
  have hcross : ∀ x, G.Adj u x → ¬(x ∈ A ↔ u ∈ A) := fun x hx hx' =>
    not_two_own G hcub hA huv (G.adj_symm hx) (G.adj_symm ((hadj x).1 hx)) hx'.symm
      (hside.symm.trans hx'.symm)
  refine ⟨hside, hcross, ?_, ?_⟩
  · exact filter_eq_empty_iff.2 fun y hy h => hcross y ((mem_neighborFinset _ _ _).1 hy) h
  · refine filter_eq_empty_iff.2 fun y hy h => hcross y ((hadj y).2 ((mem_neighborFinset _ _ _).1 hy)) ?_
    exact h.trans hside.symm

/-- 2. At most one common neighbour (port) of an open-twin pair is bad. -/
theorem at_most_one_bad_port (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) {A : Finset V} (hA : IsMaxCut G A)
    {u v : V} (huv : u ≠ v) (hN : G.neighborFinset u = G.neighborFinset v) {x1 x2 : V}
    (h12 : x1 ≠ x2) (h1 : G.Adj u x1) (h2 : G.Adj u x2) (hb1 : ¬IsGood G A x1)
    (hb2 : ¬IsGood G A x2) : False := by
  obtain ⟨hside, hcross, hgu, hgv⟩ := twins_good_same_side G hcub hA huv hN
  have hadj : ∀ x, G.Adj u x ↔ G.Adj v x := fun x => by
    rw [← mem_neighborFinset, hN, mem_neighborFinset]
  obtain ⟨x3, hx3⟩ : (G.neighborFinset u \ {x1, x2}).Nonempty := by
    have := le_card_sdiff {x1, x2} (G.neighborFinset u)
    rw [card_neighborFinset_eq_degree, hcub u] at this
    have := card_le_two (a := x1) (b := x2)
    exact card_pos.1 (by omega)
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or, mem_neighborFinset] at hx3
  obtain ⟨h3, h31, h32⟩ := hx3
  have hnuv : ¬G.Adj u v := fun h => G.irrefl ((hadj u).2 (G.adj_symm h))
  have hn12 : ¬G.Adj x1 x2 := fun h => not_triangle htf h1 h2 h
  have hv1 := (hadj x1).1 h1
  have hv2 := (hadj x2).1 h2
  have hu1 : u ≠ x1 := G.ne_of_adj h1
  have hu2 : u ≠ x2 := G.ne_of_adj h2
  have hv1' : v ≠ x1 := G.ne_of_adj hv1
  have hv2' : v ≠ x2 := G.ne_of_adj hv2
  have hS1 : u ∉ ({v, x1, x2} : Finset V) := by simp [huv, hu1, hu2]
  have hS2 : v ∉ ({x1, x2} : Finset V) := by simp [hv1', hv2']
  have hS3 : x1 ∉ ({x2} : Finset V) := by simp [h12]
  have hflip := flip_formula G hcub A {u, v, x1, x2}
  simp only [sum_insert hS1, sum_insert hS2, sum_insert hS3, sum_singleton,
    same_of_good G hgu, same_of_good G hgv, same_of_bad G hcub hA hb1,
    same_of_bad G hcub hA hb2] at hflip
  have hc1 := hcross x1 h1
  have hc2 := hcross x2 h2
  have hzero : cutSize G (symmDiff A {u, v, x1, x2}) = cutSize G A := by
    by_cases huA : u ∈ A
    · have hvA : v ∈ A := hside.1 huA
      have hx1 : x1 ∉ A := fun h => hc1 (iff_of_true h huA)
      have hx2 : x2 ∉ A := fun h => hc2 (iff_of_true h huA)
      simp [sgn, huA, hvA, hx1, hx2, h1, h2, hv1, hv2, G.adj_comm x1 u,
        G.adj_comm x2 u, G.adj_comm x1 v, G.adj_comm x2 v, hnuv, G.adj_comm v u, hn12,
        G.adj_comm x2 x1] at hflip
      omega
    · have hvA : v ∉ A := fun h => huA (hside.2 h)
      have hx1 : x1 ∈ A := by_contra fun h => hc1 (iff_of_false h huA)
      have hx2 : x2 ∈ A := by_contra fun h => hc2 (iff_of_false h huA)
      simp [sgn, huA, hvA, hx1, hx2, h1, h2, hv1, hv2, G.adj_comm x1 u,
        G.adj_comm x2 u, G.adj_comm x1 v, G.adj_comm x2 v, hnuv, G.adj_comm v u, hn12,
        G.adj_comm x2 x1] at hflip
      omega
  have hA' := isMaxCut_of_eq G hA hzero
  have hc3 := (twins_good_same_side G hcub hA' huv hN).2.1 x3 h3
  have hc3' := hcross x3 h3
  have hx3u : x3 ≠ u := G.ne_of_adj h3 |>.symm
  have hx3v : x3 ≠ v := G.ne_of_adj ((hadj x3).1 h3) |>.symm
  simp [mem_symmDiff, hx3u, hx3v, h31, h32] at hc3
  tauto

/-- 3. If `u ≠ v` are bad, on the same side, with a common cross neighbour `a`, then `a` is
good (flip `{u, v, a}` would gain one edge). -/
theorem type2_common_nbr_good (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) {A : Finset V} (hA : IsMaxCut G A)
    {u v a : V} (huv : u ≠ v) (hbu : ¬IsGood G A u) (hbv : ¬IsGood G A v)
    (hside : u ∈ A ↔ v ∈ A) (hua : G.Adj u a) (hva : G.Adj v a) (hca : ¬(a ∈ A ↔ u ∈ A)) :
    IsGood G A a := by
  by_contra hba
  have hnuv : ¬G.Adj u v := fun h => not_triangle htf h hua hva
  have hua' : u ≠ a := G.ne_of_adj hua
  have hva' : v ≠ a := G.ne_of_adj hva
  have hS1 : u ∉ ({v, a} : Finset V) := by simp [huv, hua']
  have hS2 : v ∉ ({a} : Finset V) := by simp [hva']
  have hflip := flip_formula G hcub A {u, v, a}
  simp only [sum_insert hS1, sum_insert hS2, sum_singleton, same_of_bad G hcub hA hbu,
    same_of_bad G hcub hA hbv, same_of_bad G hcub hA hba] at hflip
  have hmax : (cutSize G (symmDiff A {u, v, a}) : ℤ) ≤ cutSize G A := by exact_mod_cast hA _
  by_cases huA : u ∈ A
  · have hvA : v ∈ A := hside.1 huA
    have hxa : a ∉ A := fun h => hca (iff_of_true h huA)
    simp [sgn, huA, hvA, hxa, hua, hva, G.adj_comm a u, G.adj_comm a v, hnuv,
      G.adj_comm v u] at hflip
    linarith
  · have hvA : v ∉ A := fun h => huA (hside.2 h)
    have hxa : a ∈ A := by_contra fun h => hca (iff_of_false h huA)
    simp [sgn, huA, hvA, hxa, hua, hva, G.adj_comm a u, G.adj_comm a v, hnuv,
      G.adj_comm v u] at hflip
    linarith

lemma iff_aux {p q r s : Prop} (h1 : q ↔ s) (h2 : ¬(s ↔ r)) (h3 : ¬(r ↔ p)) (h4 : ¬(q ↔ p)) :
    False := by
  tauto

/-- 4. In the setting of 3 with two common cross neighbours `a ≠ b`, the third neighbour `t`
of `a` is good (flip `{u, v, a, b}` has zero change). -/
theorem square_third_nbr_good (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) {A : Finset V} (hA : IsMaxCut G A)
    {u v a b t : V} (huv : u ≠ v) (hbu : ¬IsGood G A u) (hbv : ¬IsGood G A v)
    (hside : u ∈ A ↔ v ∈ A) (hab : a ≠ b) (hua : G.Adj u a) (hva : G.Adj v a)
    (hub : G.Adj u b) (hvb : G.Adj v b) (hca : ¬(a ∈ A ↔ u ∈ A)) (hcb : ¬(b ∈ A ↔ u ∈ A))
    (hat : G.Adj a t) (htu : t ≠ u) (htv : t ≠ v) : IsGood G A t := by
  have hga := type2_common_nbr_good G hcub htf hA huv hbu hbv hside hua hva hca
  have hgb := type2_common_nbr_good G hcub htf hA huv hbu hbv hside hub hvb hcb
  by_contra hbt
  obtain ⟨t', ht'⟩ := filter_nonempty_iff.1 (nonempty_iff_ne_empty.2 hbt)
  rw [mem_neighborFinset] at ht'
  obtain ⟨htt', ht'A⟩ := ht'
  have hcat : ¬(t ∈ A ↔ a ∈ A) := fun h =>
    (filter_eq_empty_iff.1 hga) ((mem_neighborFinset _ _ _).2 hat) h
  have hnuv : ¬G.Adj u v := fun h => not_triangle htf h hua hva
  have hnab : ¬G.Adj a b := fun h => not_triangle htf hua hub h
  have hua' : u ≠ a := G.ne_of_adj hua
  have hva' : v ≠ a := G.ne_of_adj hva
  have hub' : u ≠ b := G.ne_of_adj hub
  have hvb' : v ≠ b := G.ne_of_adj hvb
  have hS1 : u ∉ ({v, a, b} : Finset V) := by simp [huv, hua', hub']
  have hS2 : v ∉ ({a, b} : Finset V) := by simp [hva', hvb']
  have hS3 : a ∉ ({b} : Finset V) := by simp [hab]
  have hflip := flip_formula G hcub A {u, v, a, b}
  simp only [sum_insert hS1, sum_insert hS2, sum_insert hS3, sum_singleton,
    same_of_bad G hcub hA hbu, same_of_bad G hcub hA hbv, same_of_good G hga,
    same_of_good G hgb] at hflip
  have hzero : cutSize G (symmDiff A {u, v, a, b}) = cutSize G A := by
    by_cases huA : u ∈ A
    · have hvA : v ∈ A := hside.1 huA
      have hxa : a ∉ A := fun h => hca (iff_of_true h huA)
      have hxb : b ∉ A := fun h => hcb (iff_of_true h huA)
      simp [sgn, huA, hvA, hxa, hxb, hua, hva, hub, hvb, G.adj_comm a u,
        G.adj_comm a v, G.adj_comm b u, G.adj_comm b v, hnuv, G.adj_comm v u, hnab,
        G.adj_comm b a] at hflip
      omega
    · have hvA : v ∉ A := fun h => huA (hside.2 h)
      have hxa : a ∈ A := by_contra fun h => hca (iff_of_false h huA)
      have hxb : b ∈ A := by_contra fun h => hcb (iff_of_false h huA)
      simp [sgn, huA, hvA, hxa, hxb, hua, hva, hub, hvb, G.adj_comm a u,
        G.adj_comm a v, G.adj_comm b u, G.adj_comm b v, hnuv, G.adj_comm v u, hnab,
        G.adj_comm b a] at hflip
      omega
  have hA' := isMaxCut_of_eq G hA hzero
  have hta : t ≠ a := (G.ne_of_adj hat).symm
  have htb : t ≠ b := by intro h; rw [h] at hat; exact hnab hat
  have ht'u : t' ≠ u := by
    intro h; rw [h] at htt'; exact not_triangle htf (G.adj_symm hua) hat (G.adj_symm htt')
  have ht'v : t' ≠ v := by
    intro h; rw [h] at htt'; exact not_triangle htf (G.adj_symm hva) hat (G.adj_symm htt')
  have ht'a : t' ≠ a := by intro h; rw [h] at ht'A; exact hcat ht'A.symm
  have ht'b : t' ≠ b := by
    intro h; rw [h] at ht'A
    exact iff_aux ht'A hcat hca hcb
  have hat' : a ≠ t' := Ne.symm ht'a
  refine not_two_own G hcub hA' hat' (G.adj_symm hat) htt' ?_ ?_
  · have ha1 : a ∈ symmDiff A {u, v, a, b} ↔ a ∉ A := by simp [mem_symmDiff]
    have ht1 : t ∈ symmDiff A {u, v, a, b} ↔ t ∈ A := by simp [mem_symmDiff, htu, htv, hta, htb]
    rw [ha1, ht1]
    exact ⟨fun h => by_contra fun ht => hcat (iff_of_false ht h),
      fun ht ha => hcat (iff_of_true ht ha)⟩
  · simp [mem_symmDiff, htu, htv, hta, htb, ht'u, ht'v, ht'a, ht'b]; exact ht'A


/-! ## L7 square facts (second follow-up) -/

lemma iff_xx {p q r : Prop} (h1 : ¬(p ↔ q)) (h2 : ¬(q ↔ r)) : p ↔ r := by tauto
lemma iff_ix {p q r : Prop} (h1 : p ↔ q) (h2 : ¬(q ↔ r)) : ¬(p ↔ r) := by tauto
lemma iff_xi {p q r : Prop} (h1 : ¬(p ↔ q)) (h2 : q ↔ r) : ¬(p ↔ r) := by tauto

lemma ne_of_side {A : Finset V} {x y : V} (h : ¬(x ∈ A ↔ y ∈ A)) : x ≠ y := by
  rintro rfl; exact h Iff.rfl

lemma side_flip_in_out {A S : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∉ S) :
    (x ∈ symmDiff A S ↔ y ∈ symmDiff A S) ↔ ¬(x ∈ A ↔ y ∈ A) := by
  have h1 : x ∈ symmDiff A S ↔ x ∉ A := by simp [mem_symmDiff, hx]
  have h2 : y ∈ symmDiff A S ↔ y ∈ A := by simp [mem_symmDiff, hy]
  rw [h1, h2]; tauto

lemma side_flip_out_out {A S : Finset V} {x y : V} (hx : x ∉ S) (hy : y ∉ S) :
    (x ∈ symmDiff A S ↔ y ∈ symmDiff A S) ↔ (x ∈ A ↔ y ∈ A) := by
  have h1 : x ∈ symmDiff A S ↔ x ∈ A := by simp [mem_symmDiff, hx]
  have h2 : y ∈ symmDiff A S ↔ y ∈ A := by simp [mem_symmDiff, hy]
  rw [h1, h2]

lemma nbr_eq_three (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : G.IsRegularOfDegree 3)
    {x p q r : V} (hp : G.Adj x p) (hq : G.Adj x q) (hr : G.Adj x r) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) : G.neighborFinset x = {p, q, r} := by
  symm
  apply eq_of_subset_of_card_le
  · intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with h | h | h <;> rw [h, mem_neighborFinset] <;> assumption
  · rw [card_neighborFinset_eq_degree, hcub x, card_eq_three.2 ⟨p, q, r, hpq, hpr, hqr, rfl⟩]

/-- L7b: flipping a type-2 square does not change the cut. -/
lemma square_flip_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) {A : Finset V} (hA : IsMaxCut G A)
    {u v a b : V} (huv : u ≠ v) (hbu : ¬IsGood G A u) (hbv : ¬IsGood G A v)
    (hside : u ∈ A ↔ v ∈ A) (hab : a ≠ b) (hua : G.Adj u a) (hva : G.Adj v a)
    (hub : G.Adj u b) (hvb : G.Adj v b) (hca : ¬(a ∈ A ↔ u ∈ A)) (hcb : ¬(b ∈ A ↔ u ∈ A)) :
    cutSize G (symmDiff A {u, v, a, b}) = cutSize G A := by
  have hga := type2_common_nbr_good G hcub htf hA huv hbu hbv hside hua hva hca
  have hgb := type2_common_nbr_good G hcub htf hA huv hbu hbv hside hub hvb hcb
  have hnuv : ¬G.Adj u v := fun h => not_triangle htf h hua hva
  have hnab : ¬G.Adj a b := fun h => not_triangle htf hua hub h
  have hua' : u ≠ a := G.ne_of_adj hua
  have hva' : v ≠ a := G.ne_of_adj hva
  have hub' : u ≠ b := G.ne_of_adj hub
  have hvb' : v ≠ b := G.ne_of_adj hvb
  have hS1 : u ∉ ({v, a, b} : Finset V) := by simp [huv, hua', hub']
  have hS2 : v ∉ ({a, b} : Finset V) := by simp [hva', hvb']
  have hS3 : a ∉ ({b} : Finset V) := by simp [hab]
  have hflip := flip_formula G hcub A {u, v, a, b}
  simp only [sum_insert hS1, sum_insert hS2, sum_insert hS3, sum_singleton,
    same_of_bad G hcub hA hbu, same_of_bad G hcub hA hbv, same_of_good G hga,
    same_of_good G hgb] at hflip
  by_cases huA : u ∈ A
  · have hvA : v ∈ A := hside.1 huA
    have hxa : a ∉ A := fun h => hca (iff_of_true h huA)
    have hxb : b ∉ A := fun h => hcb (iff_of_true h huA)
    simp [sgn, huA, hvA, hxa, hxb, hua, hva, hub, hvb, G.adj_comm a u,
      G.adj_comm a v, G.adj_comm b u, G.adj_comm b v, hnuv, G.adj_comm v u, hnab,
      G.adj_comm b a] at hflip
    omega
  · have hvA : v ∉ A := fun h => huA (hside.2 h)
    have hxa : a ∈ A := by_contra fun h => hca (iff_of_false h huA)
    have hxb : b ∈ A := by_contra fun h => hcb (iff_of_false h huA)
    simp [sgn, huA, hvA, hxa, hxb, hua, hva, hub, hvb, G.adj_comm a u,
      G.adj_comm a v, G.adj_comm b u, G.adj_comm b v, hnuv, G.adj_comm v u, hnab,
      G.adj_comm b a] at hflip
    omega

/-- L7f: the third neighbour `t` of a square good vertex `a` is not a good vertex of another
square, i.e. `t` cannot have two bad cross neighbours `u2 ≠ v2`. -/
theorem square_third_nbr_not_square_good (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) {A : Finset V} (hA : IsMaxCut G A)
    {u v a b t u2 v2 : V} (huv : u ≠ v) (hbu : ¬IsGood G A u) (hbv : ¬IsGood G A v)
    (hside : u ∈ A ↔ v ∈ A) (hab : a ≠ b) (hua : G.Adj u a) (hva : G.Adj v a)
    (hub : G.Adj u b) (hvb : G.Adj v b) (hca : ¬(a ∈ A ↔ u ∈ A)) (hcb : ¬(b ∈ A ↔ u ∈ A))
    (hat : G.Adj a t) (htu : t ≠ u) (htv : t ≠ v)
    (hu2v2 : u2 ≠ v2) (htu2 : G.Adj t u2) (htv2 : G.Adj t v2) (hbu2 : ¬IsGood G A u2)
    (hbv2 : ¬IsGood G A v2) (hcu2 : ¬(u2 ∈ A ↔ t ∈ A)) (hcv2 : ¬(v2 ∈ A ↔ t ∈ A)) : False := by
  have hga := type2_common_nbr_good G hcub htf hA huv hbu hbv hside hua hva hca
  have hgb := type2_common_nbr_good G hcub htf hA huv hbu hbv hside hub hvb hcb
  have hcat : ¬(t ∈ A ↔ a ∈ A) := fun h =>
    (filter_eq_empty_iff.1 hga) ((mem_neighborFinset _ _ _).2 hat) h
  have hnab : ¬G.Adj a b := fun h => not_triangle htf hua hub h
  have hA' := isMaxCut_of_eq G hA (square_flip_eq G hcub htf hA huv hbu hbv hside hab hua hva
    hub hvb hca hcb)
  have htS : t ∉ ({u, v, a, b} : Finset V) := by
    have hta : t ≠ a := (G.ne_of_adj hat).symm
    have htb : t ≠ b := by intro h; rw [h] at hat; exact hnab hat
    simp [htu, htv, hta, htb]
  have htu' : t ∈ A ↔ u ∈ A := iff_xx hcat hca
  -- a bad vertex `z` across from `t` stays bad after the flip
  have key : ∀ z, ¬IsGood G A z → ¬(z ∈ A ↔ t ∈ A) →
      ¬IsGood G (symmDiff A {u, v, a, b}) z := by
    intro z hbz hcz hgz
    have hzu : ¬(z ∈ A ↔ u ∈ A) := iff_xi hcz htu'
    have hzv : ¬(z ∈ A ↔ v ∈ A) := iff_xi hzu hside
    obtain ⟨p, hp⟩ := filter_nonempty_iff.1 (nonempty_iff_ne_empty.2 hbz)
    have hza : z ≠ a := by intro h; rw [h] at hbz; exact hbz hga
    have hzb : z ≠ b := by intro h; rw [h] at hbz; exact hbz hgb
    have hzS : z ∉ ({u, v, a, b} : Finset V) := by
      simp [ne_of_side hzu, ne_of_side hzv, hza, hzb]
    have hpa : p ≠ a := by
      intro h; rw [h] at hp
      exact (filter_eq_empty_iff.1 hga)
        ((mem_neighborFinset _ _ _).2 (G.adj_symm ((mem_neighborFinset _ _ _).1 hp.1))) hp.2.symm
    have hpb : p ≠ b := by
      intro h; rw [h] at hp
      exact (filter_eq_empty_iff.1 hgb)
        ((mem_neighborFinset _ _ _).2 (G.adj_symm ((mem_neighborFinset _ _ _).1 hp.1))) hp.2.symm
    have hpS : p ∉ ({u, v, a, b} : Finset V) := by
      simp [ne_of_side (iff_ix hp.2 hzu), ne_of_side (iff_ix hp.2 hzv), hpa, hpb]
    exact (filter_eq_empty_iff.1 hgz) hp.1 ((side_flip_out_out hpS hzS).2 hp.2)
  have haS : a ∈ ({u, v, a, b} : Finset V) := by simp
  have hat' : a ∈ symmDiff A {u, v, a, b} ↔ t ∈ symmDiff A {u, v, a, b} :=
    (side_flip_in_out haS htS).2 (fun h => hcat h.symm)
  obtain ⟨w, htw, hwc, hwg⟩ :=
    bad_has_good_cross_neighbour G hcub htf hA' t a (G.adj_symm hat) hat'
  have hau2 : a ≠ u2 := by intro h; rw [← h] at hbu2; exact hbu2 hga
  have hav2 : a ≠ v2 := by intro h; rw [← h] at hbv2; exact hbv2 hga
  have hNt := nbr_eq_three G hcub (G.adj_symm hat) htu2 htv2 hau2 hav2 hu2v2
  have hw : w ∈ G.neighborFinset t := (mem_neighborFinset _ _ _).2 htw
  rw [hNt] at hw
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with h | h | h <;> rw [h] at hwc hwg
  · exact hwc hat'
  · exact key u2 hbu2 hcu2 hwg
  · exact key v2 hbv2 hcv2 hwg

/-- L7c': the third neighbours of the two square good vertices differ (else `a`, `b` would be
twins with two bad ports `u`, `v`). -/
theorem square_third_nbrs_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) {A : Finset V} (hA : IsMaxCut G A)
    {u v a b t : V} (huv : u ≠ v) (hbu : ¬IsGood G A u) (hbv : ¬IsGood G A v)
    (hab : a ≠ b) (hua : G.Adj u a) (hva : G.Adj v a) (hub : G.Adj u b) (hvb : G.Adj v b)
    (hat : G.Adj a t) (hbt : G.Adj b t) (htu : t ≠ u) (htv : t ≠ v) : False := by
  have hNa := nbr_eq_three G hcub (G.adj_symm hua) (G.adj_symm hva) hat huv htu.symm htv.symm
  have hNb := nbr_eq_three G hcub (G.adj_symm hub) (G.adj_symm hvb) hbt huv htu.symm htv.symm
  exact at_most_one_bad_port G hcub htf hA hab (hNa.trans hNb.symm) huv (G.adj_symm hua)
    (G.adj_symm hva) hbu hbv

/-- L7d: a type-2 class has no third member: a bad neighbour `w ∉ {u, v}` of a square good
vertex `a` is impossible. -/
theorem type2_no_third (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) {A : Finset V} (hA : IsMaxCut G A)
    {u v a b w : V} (huv : u ≠ v) (hbu : ¬IsGood G A u) (hbv : ¬IsGood G A v)
    (hside : u ∈ A ↔ v ∈ A) (hab : a ≠ b) (hua : G.Adj u a) (hva : G.Adj v a)
    (hub : G.Adj u b) (hvb : G.Adj v b) (hca : ¬(a ∈ A ↔ u ∈ A)) (hcb : ¬(b ∈ A ↔ u ∈ A))
    (haw : G.Adj a w) (hwu : w ≠ u) (hwv : w ≠ v) (hbw : ¬IsGood G A w) : False :=
  hbw (square_third_nbr_good G hcub htf hA huv hbu hbv hside hab hua hva hub hvb hca hcb haw
    hwu hwv)

/-- L7e: a bad port `c` of a twin pair `{y, y'}` has no type-2 partner: no bad `c2 ≠ c` shares
a cross neighbour `a` with `c`. -/
theorem bad_port_not_type2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) {A : Finset V} (hA : IsMaxCut G A)
    {y y' c c2 a : V} (hyy : y ≠ y') (hN : G.neighborFinset y = G.neighborFinset y')
    (hyc : G.Adj y c) (hbc : ¬IsGood G A c) (hcc2 : c ≠ c2) (hbc2 : ¬IsGood G A c2)
    (hca : G.Adj c a) (hc2a : G.Adj c2 a) (hxa : ¬(a ∈ A ↔ c ∈ A)) : False := by
  obtain ⟨hside, hcross, -, -⟩ := twins_good_same_side G hcub hA hyy hN
  have hy'c : G.Adj y' c := by
    rw [← mem_neighborFinset, ← hN, mem_neighborFinset]; exact hyc
  have hc1 := hcross c hyc
  have hC2 : ((G.neighborFinset c).filter fun z => ¬(z ∈ A ↔ c ∈ A)).card = 2 := by
    have := card_filter_add_card_filter_not (s := G.neighborFinset c) (fun z => z ∈ A ↔ c ∈ A)
    have h1 := same_of_bad G hcub hA hbc
    unfold sameCount at h1
    rw [card_neighborFinset_eq_degree, hcub c, h1] at this
    omega
  have hsub : ({y, y'} : Finset V) ⊆ (G.neighborFinset c).filter fun z => ¬(z ∈ A ↔ c ∈ A) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rw [mem_filter, mem_neighborFinset]
    rcases hz with h | h <;> rw [h]
    · exact ⟨G.adj_symm hyc, fun h' => hc1 h'.symm⟩
    · exact ⟨G.adj_symm hy'c, fun h' => hc1 (h'.symm.trans hside.symm)⟩
  have hCeq := (eq_of_subset_of_card_le hsub (by rw [hC2, card_pair hyy])).symm
  have haC : a ∈ (G.neighborFinset c).filter fun z => ¬(z ∈ A ↔ c ∈ A) :=
    mem_filter.2 ⟨(mem_neighborFinset _ _ _).2 hca, hxa⟩
  rw [hCeq] at haC
  simp only [mem_insert, mem_singleton] at haC
  have hyc2 : G.Adj y c2 := by
    rcases haC with h | h
    · rw [h] at hc2a; exact G.adj_symm hc2a
    · rw [h] at hc2a
      rw [← mem_neighborFinset, hN, mem_neighborFinset]; exact G.adj_symm hc2a
  exact at_most_one_bad_port G hcub htf hA hyy hN hcc2 hyc hyc2 hbc hbc2

end IdentifyingCodeEquality


namespace IdentifyingCodeEquality

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Closed neighbourhood as a finset. -/
def closedNbhd (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  insert v (G.neighborFinset v)

/-- `C` is an identifying code of `G` (closed neighbourhoods): all traces are nonempty
and pairwise distinct. -/
def IsIdentifyingCode (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : Prop :=
  (∀ v, (closedNbhd G v ∩ C).Nonempty) ∧
  ∀ u v, closedNbhd G u ∩ C = closedNbhd G v ∩ C → u = v

/-! ### 1. Monotonicity -/

theorem IsIdentifyingCode.mono {G : SimpleGraph V} [DecidableRel G.Adj] {C D : Finset V}
    (h : IsIdentifyingCode G C) (hCD : C ⊆ D) : IsIdentifyingCode G D := by
  refine ⟨fun v => (h.1 v).mono (inter_subset_inter subset_rfl hCD), fun u v huv => h.2 u v ?_⟩
  have key : ∀ w, closedNbhd G w ∩ C = (closedNbhd G w ∩ D) ∩ C := fun w => by
    rw [inter_assoc, inter_eq_right.mpr hCD]
  rw [key u, key v, huv]

/-! ### 2. Codes containing one side of a near-bipartition -/

section Side

variable {G : SimpleGraph V} [DecidableRel G.Adj] {A D : Finset V}

lemma closedNbhd_mem {v z : V} : z ∈ closedNbhd G v ↔ z = v ∨ G.Adj v z := by
  simp [closedNbhd]

/-- With at most one same-side neighbour, a cubic graph gives every vertex at least two
neighbours on the other side. -/
theorem two_le_cross (hcub : G.IsRegularOfDegree 3)
    (hA : ∀ v, ((G.neighborFinset v).filter fun y => y ∈ A ↔ v ∈ A).card ≤ 1) (v : V) :
    2 ≤ ((G.neighborFinset v).filter fun y => ¬(y ∈ A ↔ v ∈ A)).card := by
  have h1 := card_filter_add_card_filter_not
    (s := G.neighborFinset v) (fun y => y ∈ A ↔ v ∈ A)
  rw [card_neighborFinset_eq_degree, hcub v] at h1
  have := hA v
  omega

theorem exists_nbr_in_side (hcub : G.IsRegularOfDegree 3)
    (hA : ∀ v, ((G.neighborFinset v).filter fun y => y ∈ A ↔ v ∈ A).card ≤ 1)
    {v : V} (hv : v ∉ A) (u : V) : ∃ w, G.Adj v w ∧ w ∈ A ∧ w ≠ u := by
  obtain ⟨w, hw, hwu⟩ := exists_mem_ne (two_le_cross hcub hA v) u
  rw [mem_filter, mem_neighborFinset] at hw
  exact ⟨w, hw.1, by tauto, hwu⟩

/-- Every trace on a superset of `A` is nonempty. -/
theorem side_trace_nonempty (hcub : G.IsRegularOfDegree 3)
    (hA : ∀ v, ((G.neighborFinset v).filter fun y => y ∈ A ↔ v ∈ A).card ≤ 1)
    (hAD : A ⊆ D) (v : V) : (closedNbhd G v ∩ D).Nonempty := by
  by_cases hv : v ∈ A
  · exact ⟨v, mem_inter.2 ⟨mem_insert_self _ _, hAD hv⟩⟩
  · obtain ⟨w, hw, hwA, -⟩ := exists_nbr_in_side hcub hA hv v
    exact ⟨w, mem_inter.2 ⟨mem_insert_of_mem ((mem_neighborFinset _ _ _).2 hw), hAD hwA⟩⟩

lemma trace_key (hAD : A ⊆ D) {u v : V}
    (h : closedNbhd G u ∩ D = closedNbhd G v ∩ D) (z : V) (hz : z ∈ A) :
    (z = u ∨ G.Adj u z ↔ z = v ∨ G.Adj v z) := by
  have := congrArg (z ∈ ·) h
  simpa [closedNbhd_mem, hAD hz] using this

/-- No collision between a vertex of `A` and a vertex outside `A` (triangle-freeness). -/
lemma no_mixed_collision (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3)
    (hA : ∀ v, ((G.neighborFinset v).filter fun y => y ∈ A ↔ v ∈ A).card ≤ 1)
    (hAD : A ⊆ D) {u v : V} (hu : u ∈ A) (hv : v ∉ A)
    (h : closedNbhd G u ∩ D = closedNbhd G v ∩ D) : False := by
  have huv : u ≠ v := fun e => hv (e ▸ hu)
  have hvu : G.Adj v u := by
    have := (trace_key hAD h u hu).1 (Or.inl rfl)
    tauto
  obtain ⟨w, hvw, hwA, hwu⟩ := exists_nbr_in_side hcub hA hv u
  have huw : G.Adj u w := by
    have := (trace_key hAD h w hwA).2 (Or.inr hvw)
    tauto
  exact htf {u, v, w} (is3Clique_triple_iff.2 ⟨hvu.symm, huw, hvw⟩)

/-- Collision structure for codes containing `A`: colliding vertices are either adjacent
vertices of `A`, or two vertices outside `A` with the same neighbours in `A`. -/
theorem side_code_collision (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3)
    (hA : ∀ v, ((G.neighborFinset v).filter fun y => y ∈ A ↔ v ∈ A).card ≤ 1)
    (hAD : A ⊆ D) {u v : V} (huv : u ≠ v)
    (h : closedNbhd G u ∩ D = closedNbhd G v ∩ D) :
    (u ∈ A ∧ v ∈ A ∧ G.Adj u v) ∨
      (u ∉ A ∧ v ∉ A ∧ G.neighborFinset u ∩ A = G.neighborFinset v ∩ A) := by
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
  · left
    refine ⟨hu, hv, ?_⟩
    have := (trace_key hAD h u hu).1 (Or.inl rfl)
    rcases this with e | e
    · exact absurd e huv
    · exact e.symm
  · exact (no_mixed_collision hcub htf hA hAD hu hv h).elim
  · exact (no_mixed_collision hcub htf hA hAD hv hu h.symm).elim
  · right
    refine ⟨hu, hv, ?_⟩
    ext y
    simp only [mem_inter, mem_neighborFinset]
    constructor <;> rintro ⟨hadj, hy⟩ <;> refine ⟨?_, hy⟩
    · have hk := trace_key hAD h y hy
      have : y ≠ v := fun e => hv (e ▸ hy)
      tauto
    · have hk := trace_key hAD h y hy
      have : y ≠ u := fun e => hu (e ▸ hy)
      tauto

end Side

/-! ### 3. Double blocks -/

set_option linter.unusedSimpArgs false in
/-- prove-02 §4. A double block with sides `{x,a,b}`, `{y,c,e}` (missing edge `xy`), where
`a,b,c,e` have all neighbours inside the block. Replacing `D ∩ {a,b,c,e}` by `{a,c}`, with
`x ∈ D`, gives an identifying code as soon as the traces of vertices outside the block
are nonempty and pairwise distinct. -/
theorem double_block_code {G : SimpleGraph V} [DecidableRel G.Adj] {x a b y c e : V}
    (hdist : [x, a, b, y, c, e].Nodup)
    (hNa : G.neighborFinset a = {y, c, e}) (hNb : G.neighborFinset b = {y, c, e})
    (hNc : G.neighborFinset c = {a, b, x}) (hNe : G.neighborFinset e = {a, b, x})
    (hxy : ¬ G.Adj x y) (D : Finset V) (hxD : x ∈ D)
    (hout_ne : ∀ w, w ∉ ({x, a, b, y, c, e} : Finset V) →
      (closedNbhd G w ∩ ((D \ {a, b, c, e}) ∪ {a, c})).Nonempty)
    (hout_inj : ∀ w w', w ∉ ({x, a, b, y, c, e} : Finset V) →
      w' ∉ ({x, a, b, y, c, e} : Finset V) →
      closedNbhd G w ∩ ((D \ {a, b, c, e}) ∪ {a, c}) =
        closedNbhd G w' ∩ ((D \ {a, b, c, e}) ∪ {a, c}) → w = w') :
    IsIdentifyingCode G ((D \ {a, b, c, e}) ∪ {a, c}) := by
  set D' := (D \ {a, b, c, e}) ∪ {a, c} with hD'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hdist
  obtain ⟨⟨hxa, hxb, hxy', hxc, hxe⟩, ⟨hab, hay, hac, hae⟩, ⟨hby, hbc, hbe⟩, ⟨hyc, hye⟩, hce, -⟩ :=
    hdist
  have adjA : ∀ z, G.Adj a z ↔ z = y ∨ z = c ∨ z = e := fun z => by
    rw [← mem_neighborFinset, hNa]; simp
  have adjB : ∀ z, G.Adj b z ↔ z = y ∨ z = c ∨ z = e := fun z => by
    rw [← mem_neighborFinset, hNb]; simp
  have adjC : ∀ z, G.Adj c z ↔ z = a ∨ z = b ∨ z = x := fun z => by
    rw [← mem_neighborFinset, hNc]; simp
  have adjE : ∀ z, G.Adj e z ↔ z = a ∨ z = b ∨ z = x := fun z => by
    rw [← mem_neighborFinset, hNe]; simp
  have hxa' : ¬ G.Adj x a := fun h => by
    rcases (adjA x).1 h.symm with h | h | h <;> tauto
  have hxc' : G.Adj x c := ((adjC x).2 (by tauto)).symm
  have hya' : G.Adj y a := ((adjA y).2 (by tauto)).symm
  have hyc' : ¬ G.Adj y c := fun h => by
    rcases (adjC y).1 h.symm with h | h | h <;> tauto
  have hyx' : ¬ G.Adj y x := fun h => hxy h.symm
  have aD : a ∈ D' := by simp [hD']
  have cD : c ∈ D' := by simp [hD']
  have xD : x ∈ D' := by simp [hD', hxD, hxa, hxb, hxc, hxe]
  have mem : ∀ t z, z ∈ D' → (z ∈ closedNbhd G t ∩ D' ↔ z = t ∨ G.Adj t z) := fun t z hz => by
    simp [closedNbhd_mem, hz]
  -- the decoder: block vertices are determined by membership of `x`, `a`, `c` in the trace
  let f : Finset V → V := fun T =>
    if x ∈ T then (if a ∈ T then (if c ∈ T then c else e) else x)
    else (if a ∈ T then (if c ∈ T then a else y) else b)
  have dec : ∀ t ∈ ({x, a, b, y, c, e} : Finset V), f (closedNbhd G t ∩ D') = t := by
    intro t ht
    simp only [f, mem t x xD, mem t a aD, mem t c cD]
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [adjA, adjB, adjC, adjE, hxa', hxc', hya', hyc', hyx', hxa, hxb, hxy', hxc, hxe,
        hab, hay, hac, hae, hby, hbc, hbe, hyc, hye, hce, Ne.symm hxa, Ne.symm hxb, Ne.symm hxy',
        Ne.symm hxc, Ne.symm hxe, Ne.symm hab, Ne.symm hay, Ne.symm hac, Ne.symm hae,
        Ne.symm hby, Ne.symm hbc, Ne.symm hbe, Ne.symm hyc, Ne.symm hye, Ne.symm hce]
  -- block traces contain `a` or `c`
  have blk : ∀ t ∈ ({x, a, b, y, c, e} : Finset V),
      a ∈ closedNbhd G t ∩ D' ∨ c ∈ closedNbhd G t ∩ D' := by
    intro t ht
    rw [mem t a aD, mem t c cD]
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [adjA, adjB, adjC, adjE, hxc', hya']
  -- outside traces contain neither
  have out : ∀ w, w ∉ ({x, a, b, y, c, e} : Finset V) →
      a ∉ closedNbhd G w ∩ D' ∧ c ∉ closedNbhd G w ∩ D' := by
    intro w hw
    rw [mem w a aD, mem w c cD]
    simp only [mem_insert, mem_singleton, not_or] at hw
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with h | h
      · exact h2 h.symm
      · rcases (adjA w).1 h.symm with h | h | h <;> tauto
    · rcases h with h | h
      · exact h5 h.symm
      · rcases (adjC w).1 h.symm with h | h | h <;> tauto
  refine ⟨fun v => ?_, fun u v huv => ?_⟩
  · by_cases hv : v ∈ ({x, a, b, y, c, e} : Finset V)
    · rcases blk v hv with h | h
      · exact ⟨a, h⟩
      · exact ⟨c, h⟩
    · exact hout_ne v hv
  · by_cases hu : u ∈ ({x, a, b, y, c, e} : Finset V) <;>
      by_cases hv : v ∈ ({x, a, b, y, c, e} : Finset V)
    · rw [← dec u hu, ← dec v hv, huv]
    · exfalso
      have := out v hv
      rcases blk u hu with h | h <;> rw [huv] at h <;> tauto
    · exfalso
      have := out u hu
      rcases blk v hv with h | h <;> rw [← huv] at h <;> tauto
    · exact hout_inj u v hu hv huv

/-! ### 4. Closing the gaps of `double_block_code` -/

/-- In a cubic graph, three distinct neighbours are the whole neighbourhood. -/
theorem neighborFinset_eq_of_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) {v p q r : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : G.Adj v p) (hq : G.Adj v q) (hr : G.Adj v r) :
    G.neighborFinset v = {p, q, r} := by
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simpa
  · rw [card_neighborFinset_eq_degree, hcub v, card_eq_three.2 ⟨p, q, r, hpq, hpr, hqr, rfl⟩]

/-- Replacing `D ∩ S` by `T ⊆ S` does not change the trace of a vertex outside `S` with no
neighbour in `S`. -/
theorem trace_replace_eq {G : SimpleGraph V} [DecidableRel G.Adj] {S T D : Finset V}
    (hTS : T ⊆ S) {w : V} (hw : w ∉ S) (hadj : ∀ z ∈ S, ¬ G.Adj w z) :
    closedNbhd G w ∩ ((D \ S) ∪ T) = closedNbhd G w ∩ D := by
  ext z
  simp only [mem_inter, closedNbhd_mem, mem_union, mem_sdiff]
  have hzS : z = w ∨ G.Adj w z → z ∉ S := by
    rintro (rfl | h)
    exacts [hw, fun hm => hadj z hm h]
  constructor
  · rintro ⟨hz, hzD⟩
    exact ⟨hz, hzD.elim And.left (fun h => absurd (hTS h) (hzS hz))⟩
  · rintro ⟨hz, hzD⟩
    exact ⟨hz, Or.inl ⟨hzD, hzS hz⟩⟩

/-- The brief's `outside_trace_eq`. -/
theorem outside_trace_eq {G : SimpleGraph V} [DecidableRel G.Adj] {a b c e w : V}
    (D : Finset V) (hw : w ∉ ({a, b, c, e} : Finset V))
    (hadj : ∀ z ∈ ({a, b, c, e} : Finset V), ¬ G.Adj w z) :
    closedNbhd G w ∩ ((D \ {a, b, c, e}) ∪ {a, c}) = closedNbhd G w ∩ D :=
  trace_replace_eq (by intro z; simp; tauto) hw hadj

/-- `double_block_code` from adjacency facts and degree 3, with the outside hypotheses stated
on the original set `D`. -/
theorem double_block_code_of_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) {x a b y c e : V}
    (hdist : [x, a, b, y, c, e].Nodup)
    (hay : G.Adj a y) (hac : G.Adj a c) (hae : G.Adj a e)
    (hby : G.Adj b y) (hbc : G.Adj b c) (hbe : G.Adj b e)
    (hxc : G.Adj x c) (hxe : G.Adj x e) (hxy : ¬ G.Adj x y) (D : Finset V) (hxD : x ∈ D)
    (hD_ne : ∀ w, w ∉ ({x, a, b, y, c, e} : Finset V) → (closedNbhd G w ∩ D).Nonempty)
    (hD_inj : ∀ w w', w ∉ ({x, a, b, y, c, e} : Finset V) →
      w' ∉ ({x, a, b, y, c, e} : Finset V) →
      closedNbhd G w ∩ D = closedNbhd G w' ∩ D → w = w') :
    IsIdentifyingCode G ((D \ {a, b, c, e}) ∪ {a, c}) := by
  have hd := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨hxa, hxb, hxy', hxc', hxe'⟩, ⟨hab, hay', hac', hae'⟩, ⟨hby', hbc', hbe'⟩,
    ⟨hyc, hye⟩, hce, -⟩ := hd
  have hNa := neighborFinset_eq_of_adj hcub hyc hye hce hay hac hae
  have hNb := neighborFinset_eq_of_adj hcub hyc hye hce hby hbc hbe
  have hNc := neighborFinset_eq_of_adj hcub hab (Ne.symm hxa) (Ne.symm hxb)
    hac.symm hbc.symm hxc.symm
  have hNe := neighborFinset_eq_of_adj hcub hab (Ne.symm hxa) (Ne.symm hxb)
    hae.symm hbe.symm hxe.symm
  have tr : ∀ w, w ∉ ({x, a, b, y, c, e} : Finset V) →
      closedNbhd G w ∩ ((D \ {a, b, c, e}) ∪ {a, c}) = closedNbhd G w ∩ D := by
    intro w hw
    simp only [mem_insert, mem_singleton, not_or] at hw
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw
    apply outside_trace_eq D (by simp [h2, h3, h5, h6])
    intro z hz h
    have hw' : w ∈ G.neighborFinset z := (mem_neighborFinset _ _ _).2 h.symm
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [hNa] at hw'; simp at hw'; tauto
    · rw [hNb] at hw'; simp at hw'; tauto
    · rw [hNc] at hw'; simp at hw'; tauto
    · rw [hNe] at hw'; simp at hw'; tauto
  exact double_block_code hdist hNa hNb hNc hNe hxy D hxD
    (fun w hw => (tr w hw).symm ▸ hD_ne w hw)
    (fun w w' hw hw' h => hD_inj w w' hw hw' (by rwa [tr w hw, tr w' hw'] at h))


/-! ### Max-cut corollaries -/

theorem side_code_collision_of_maxCut {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (htf : G.CliqueFree 3) {A D : Finset V} (hA : IsMaxCut G A)
    (hAD : A ⊆ D) {u v : V} (huv : u ≠ v) (h : closedNbhd G u ∩ D = closedNbhd G v ∩ D) :
    (u ∈ A ∧ v ∈ A ∧ G.Adj u v) ∨
      (u ∉ A ∧ v ∉ A ∧ G.neighborFinset u ∩ A = G.neighborFinset v ∩ A) :=
  side_code_collision hcub htf (card_internal_le_one G hcub hA) hAD huv h

theorem side_trace_nonempty_of_maxCut {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) {A D : Finset V} (hA : IsMaxCut G A) (hAD : A ⊆ D) (v : V) :
    (closedNbhd G v ∩ D).Nonempty :=
  side_trace_nonempty hcub (card_internal_le_one G hcub hA) hAD v

/-! ### L10a: single block repair -/

/-- proof.md L10a. Twins `y, y'` outside the side `A` and a port `c` adjacent to `y` with an
own-side neighbour `p ∈ A`: `y ∈ N[c]`, `y ∉ N[p]`, so adding `y` to any set separates `c`
from `p` and `y` from `y'`. -/
theorem single_block_repair {G : SimpleGraph V} [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    {A : Finset V} {y y' c p : V} (D : Finset V) (hyA : y ∉ A) (hpA : p ∈ A) (hyy' : y ≠ y')
    (htw : G.neighborFinset y = G.neighborFinset y') (hyc : G.Adj y c) (hcp : G.Adj c p) :
    y ∈ closedNbhd G c ∧ y ∉ closedNbhd G p ∧
      closedNbhd G c ∩ insert y D ≠ closedNbhd G p ∩ insert y D ∧
      closedNbhd G y ∩ insert y D ≠ closedNbhd G y' ∩ insert y D := by
  have hyp : y ≠ p := fun h => hyA (h ▸ hpA)
  have h1 : y ∈ closedNbhd G c := closedNbhd_mem.2 (Or.inr hyc.symm)
  have h2 : y ∉ closedNbhd G p := by
    rw [closedNbhd_mem]
    rintro (h | h)
    · exact hyp h
    · exact htf {y, c, p} (is3Clique_triple_iff.2 ⟨hyc, h.symm, hcp⟩)
  have h3 : y ∉ closedNbhd G y' := by
    rw [closedNbhd_mem]
    rintro (h | h)
    · exact hyy' h
    · have : y ∈ G.neighborFinset y := htw ▸ (mem_neighborFinset _ _ _).2 h
      exact G.irrefl ((mem_neighborFinset _ _ _).1 this)
  refine ⟨h1, h2, fun h => ?_, fun h => ?_⟩
  · have := Finset.ext_iff.1 h y
    simp only [mem_inter, mem_insert_self, and_true] at this
    exact h2 (this.1 h1)
  · have := Finset.ext_iff.1 h y
    simp only [mem_inter, mem_insert_self, and_true] at this
    exact h3 (this.1 (closedNbhd_mem.2 (Or.inl rfl)))

end IdentifyingCodeEquality


/-!
Hitting lemma L8 (Worker A, 2026-12-12 CET): a family of sets of size ≥ 2 inside `U`,
indexed by `I`, has a hitting set `R ⊆ U` with `6 |R| ≤ 4 |I| + |U|`.
-/

namespace IdentifyingCodeEquality

open Finset

theorem exists_small_hitting {ι α : Type*} [DecidableEq α] [DecidableEq ι]
    (I : Finset ι) (U : Finset α) (F : ι → Finset α)
    (hsub : ∀ i ∈ I, F i ⊆ U) (htwo : ∀ i ∈ I, 2 ≤ (F i).card) :
    ∃ R ⊆ U, (∀ i ∈ I, (F i ∩ R).Nonempty) ∧ 6 * R.card ≤ 4 * I.card + U.card := by
  induction h : I.card using Nat.strong_induction_on generalizing I with
  | _ k ih =>
  by_cases hcol : ∃ x ∈ U, ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ x ∈ F i ∧ x ∈ F j
  · obtain ⟨x, hxU, i, hi, j, hj, hij, hxi, hxj⟩ := hcol
    set I' := I.filter (fun l => x ∉ F l) with hI'
    have hdisj : Disjoint I' {i, j} := by
      rw [Finset.disjoint_left]
      intro l hl hl2
      rw [hI', Finset.mem_filter] at hl
      rcases Finset.mem_insert.1 hl2 with rfl | hl2
      · exact hl.2 hxi
      · rw [Finset.mem_singleton.1 hl2] at hl; exact hl.2 hxj
    have hsubI : I' ∪ {i, j} ⊆ I := by
      intro l hl
      rcases Finset.mem_union.1 hl with hl | hl
      · exact (Finset.mem_filter.1 hl).1
      · rcases Finset.mem_insert.1 hl with rfl | hl
        · exact hi
        · rw [Finset.mem_singleton.1 hl]; exact hj
    have hcard : I'.card + 2 ≤ I.card := by
      have h1 := Finset.card_le_card hsubI
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hij] at h1
      exact h1
    obtain ⟨R, hRU, hhit, hR⟩ := ih I'.card (by omega) I'
      (fun l hl => hsub l (Finset.mem_filter.1 hl).1)
      (fun l hl => htwo l (Finset.mem_filter.1 hl).1) rfl
    refine ⟨insert x R, Finset.insert_subset hxU hRU, ?_, ?_⟩
    · intro l hl
      by_cases hxl : x ∈ F l
      · exact ⟨x, Finset.mem_inter.2 ⟨hxl, Finset.mem_insert_self x R⟩⟩
      · obtain ⟨y, hy⟩ := hhit l (Finset.mem_filter.2 ⟨hl, hxl⟩)
        rw [Finset.mem_inter] at hy
        exact ⟨y, Finset.mem_inter.2 ⟨hy.1, Finset.mem_insert_of_mem hy.2⟩⟩
    · have := Finset.card_insert_le x R
      omega
  · push Not at hcol
    have hne : ∀ i ∈ I, ∃ x, x ∈ F i := fun i hi =>
      Finset.card_pos.1 (by have := htwo i hi; omega)
    rcases I.eq_empty_or_nonempty with hI | ⟨i0, hi0⟩
    · exact ⟨∅, Finset.empty_subset _, by simp [hI], by simp⟩
    have : Nonempty α := ⟨(hne i0 hi0).choose⟩
    choose! g hg using hne
    refine ⟨I.image g, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      exact hsub i hi (hg i hi)
    · intro i hi
      exact ⟨g i, Finset.mem_inter.2 ⟨hg i hi, Finset.mem_image_of_mem g hi⟩⟩
    · have hpd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (F i) (F j) := by
        intro i hi j hj hij
        rw [Finset.disjoint_left]
        intro x hxi hxj
        exact hcol x (hsub i hi hxi) i hi j hj hij hxi hxj
      have hU : (I.biUnion F).card ≤ U.card :=
        Finset.card_le_card (Finset.biUnion_subset.2 hsub)
      have hsum : (I.biUnion F).card = ∑ i ∈ I, (F i).card :=
        Finset.card_biUnion hpd
      have h2 : ∑ i ∈ I, 2 ≤ ∑ i ∈ I, (F i).card := Finset.sum_le_sum htwo
      rw [Finset.sum_const_nat (fun _ _ => rfl)] at h2
      have := Finset.card_image_le (s := I) (f := g)
      omega

end IdentifyingCodeEquality


/-!
L13 of `proof.md`: γ^ID(K_{3,3}) = 4 (Explorer, 2026-12-12 CET).
Definitions copied from `formalization/Statement.lean`.
-/

namespace IdentifyingCodeEquality

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

-- (definitions `closedNbhd`, `IsIdentifyingCode` removed: duplicates of Part 2)

instance (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    Decidable (IsIdentifyingCode G C) := by
  unfold IsIdentifyingCode; infer_instance

instance : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj := fun v w =>
  inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

/-- `K_{3,3}` has an identifying code of size 4. -/
theorem K33_exists_code_card_four :
    ∃ C : Finset (Fin 3 ⊕ Fin 3),
      IsIdentifyingCode (completeBipartiteGraph (Fin 3) (Fin 3)) C ∧ C.card = 4 :=
  ⟨{Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1}, by decide, by decide⟩

/-- Every identifying code of `K_{3,3}` has at least 4 vertices. -/
theorem K33_code_card_ge_four :
    ∀ C : Finset (Fin 3 ⊕ Fin 3),
      IsIdentifyingCode (completeBipartiteGraph (Fin 3) (Fin 3)) C → 4 ≤ C.card := by
  decide

end IdentifyingCodeEquality


/-!
Twin-structure lemmas (proof.md §3, cut-free part). Worker A, 2026-12-12 CET.
-/

namespace IdentifyingCodeEquality

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Open twins. -/
def IsTwin (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Prop :=
  u ≠ v ∧ G.neighborFinset u = G.neighborFinset v

lemma nbhd_eq_three (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : G.IsRegularOfDegree 3)
    (v : V) : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.neighborFinset v = {a, b, c} := by
  have := G.card_neighborFinset_eq_degree v
  rw [hcub v] at this
  exact Finset.card_eq_three.1 this

omit [Fintype V] in
lemma distinct_of_card3 {a b c : V} (h : ({a, b, c} : Finset V).card = 3) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have two : ∀ p q : V, ({p, q} : Finset V).card ≤ 2 := fun p q => by
    have := Finset.card_insert_le p ({q} : Finset V); simpa using this
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · have e : ({a, a, c} : Finset V) = {a, c} := by ext; simp
    rw [e] at h; have := two a c; omega
  · have e : ({a, b, a} : Finset V) = {a, b} := by ext; simp; tauto
    rw [e] at h; have := two a b; omega
  · have e : ({a, b, b} : Finset V) = {a, b} := by ext; simp
    rw [e] at h; have := two a b; omega

/-- If `{x,y,z} ⊆ N(p)` with `x,y,z` distinct, then `N(p) = {x,y,z}` in a cubic graph. -/
lemma nbhd_eq_of_sub (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : G.IsRegularOfDegree 3)
    {p x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : G.Adj p x) (hy : G.Adj p y) (hz : G.Adj p z) :
    G.neighborFinset p = {x, y, z} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> simpa
  · rw [G.card_neighborFinset_eq_degree, hcub p,
      Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩]

/-- (a) Three pairwise twins force `G ≃ K_{3,3}`. -/
theorem no_three_twins (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcub : G.IsRegularOfDegree 3)
    (hK : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)))
    {u v w : V} (huv : IsTwin G u v) (huw : IsTwin G u w) (hvw : IsTwin G v w) : False := by
  obtain ⟨a, b, c, hab, hac, hbc, hN⟩ := nbhd_eq_three G hcub u
  have hNv : G.neighborFinset v = {a, b, c} := huv.2 ▸ hN
  have hNw : G.neighborFinset w = {a, b, c} := huw.2 ▸ hN
  have adjN : ∀ x y, G.neighborFinset x = {a, b, c} → (G.Adj x y ↔ y = a ∨ y = b ∨ y = c) := by
    intro x y hx
    rw [← G.mem_neighborFinset, hx]; simp
  have hu := adjN u; have hv := adjN v; have hw := adjN w
  -- distinctness across sides
  have hne : ∀ x, G.neighborFinset x = {a, b, c} → x ≠ a ∧ x ≠ b ∧ x ≠ c := by
    intro x hx
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact G.ne_of_adj ((adjN _ _ hx).2 (by simp)) rfl
  obtain ⟨hua, hub, huc⟩ := hne u hN
  obtain ⟨hva, hvb, hvc⟩ := hne v hNv
  obtain ⟨hwa, hwb, hwc⟩ := hne w hNw
  have huv' := huv.1; have huw' := huw.1; have hvw' := hvw.1
  -- neighbourhoods of a, b, c
  have hNp : ∀ p, (p = a ∨ p = b ∨ p = c) → G.neighborFinset p = {u, v, w} := by
    intro p hp
    exact nbhd_eq_of_sub G hcub huv' huw' hvw' (((hu p) hN).2 hp).symm
      (((hv p) hNv).2 hp).symm (((hw p) hNw).2 hp).symm
  have hNa := hNp a (by simp); have hNb := hNp b (by simp); have hNc := hNp c (by simp)
  have adjM : ∀ x y, G.neighborFinset x = {u, v, w} → (G.Adj x y ↔ y = u ∨ y = v ∨ y = w) := by
    intro x y hx
    rw [← G.mem_neighborFinset, hx]; simp
  -- every vertex is one of the six
  let S : V → Prop := fun z => z = u ∨ z = v ∨ z = w ∨ z = a ∨ z = b ∨ z = c
  have hclosed : ∀ x y, S x → G.Adj x y → S y := by
    intro x y hx hxy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases (hu y hN).1 hxy with h | h | h <;> simp [S, h]
    · rcases (hv y hNv).1 hxy with h | h | h <;> simp [S, h]
    · rcases (hw y hNw).1 hxy with h | h | h <;> simp [S, h]
    · rcases (adjM _ y hNa).1 hxy with h | h | h <;> simp [S, h]
    · rcases (adjM _ y hNb).1 hxy with h | h | h <;> simp [S, h]
    · rcases (adjM _ y hNc).1 hxy with h | h | h <;> simp [S, h]
  have hall : ∀ z, S z := by
    intro z
    have hr := (reachable_iff_reflTransGen u z).1 (hconn.preconnected u z)
    induction hr with
    | refl => exact Or.inl rfl
    | tail _ hadj ih => exact hclosed _ _ ih hadj
  -- the isomorphism K_{3,3} ≃g G
  let f : Fin 3 ⊕ Fin 3 → V := Sum.elim ![u, v, w] ![a, b, c]
  have finj : Function.Injective f := by
    intro p q h
    rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
      simp [f] at h ⊢ <;> first
        | exact huv' h | exact huw' h | exact hvw' h
        | exact huv' h.symm | exact huw' h.symm | exact hvw' h.symm
        | exact hab h | exact hac h | exact hbc h
        | exact hab h.symm | exact hac h.symm | exact hbc h.symm
        | exact hua h | exact hub h | exact huc h | exact hva h | exact hvb h | exact hvc h
        | exact hwa h | exact hwb h | exact hwc h
        | exact hua h.symm | exact hub h.symm | exact huc h.symm | exact hva h.symm
        | exact hvb h.symm | exact hvc h.symm | exact hwa h.symm | exact hwb h.symm
        | exact hwc h.symm
  have fsurj : Function.Surjective f := by
    intro z
    rcases hall z with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Sum.inl 0, rfl⟩
    · exact ⟨Sum.inl 1, rfl⟩
    · exact ⟨Sum.inl 2, rfl⟩
    · exact ⟨Sum.inr 0, rfl⟩
    · exact ⟨Sum.inr 1, rfl⟩
    · exact ⟨Sum.inr 2, rfl⟩
  let e : Fin 3 ⊕ Fin 3 ≃ V := Equiv.ofBijective f ⟨finj, fsurj⟩
  have hiso : ∀ {p q}, G.Adj (e p) (e q) ↔ (completeBipartiteGraph (Fin 3) (Fin 3)).Adj p q := by
    intro p q
    show G.Adj (f p) (f q) ↔ _
    rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
      simp [f, hu, hv, hw, hN, hNv, hNw, adjM, hNa, hNb, hNc, huv', huw', hvw', hab, hac, hbc,
        hua, hub, huc, hva, hvb, hvc, hwa, hwb, hwc, huv'.symm, huw'.symm, hvw'.symm, hab.symm,
        hac.symm, hbc.symm, hua.symm, hub.symm, huc.symm, hva.symm, hvb.symm, hvc.symm,
        hwa.symm, hwb.symm, hwc.symm]
  exact hK.false (RelIso.symm ⟨e, hiso⟩)

/-- (b) Double-block shape: if `y,y'` are twins with `N = {a,b,c}` and `a,b` are twins with
`N(a) = {y,y',w}`, then `w ≠ c` and `w` is not adjacent to `c`. -/
theorem double_block_shape (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (htf : G.CliqueFree 3) (hcub : G.IsRegularOfDegree 3)
    (hK : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)))
    {y y' a b c w : V} (hyy : IsTwin G y y') (hab : IsTwin G a b)
    (hNy : G.neighborFinset y = {a, b, c}) (hNa : G.neighborFinset a = {y, y', w}) :
    w ≠ c ∧ ¬ G.Adj w c := by
  have hcard3 := G.card_neighborFinset_eq_degree y
  rw [hcub y, hNy] at hcard3
  obtain ⟨hab', hac, hbc⟩ := distinct_of_card3 hcard3
  have hcard3a := G.card_neighborFinset_eq_degree a
  rw [hcub a, hNa] at hcard3a
  obtain ⟨hyy', hyw, hy'w⟩ := distinct_of_card3 hcard3a
  have hya : G.Adj y a := by rw [← G.mem_neighborFinset, hNy]; simp
  have hyc : G.Adj y c := by rw [← G.mem_neighborFinset, hNy]; simp
  have hy'c : G.Adj y' c := by rw [← G.mem_neighborFinset, ← hyy.2, hNy]; simp
  have haw : G.Adj a w := by rw [← G.mem_neighborFinset, hNa]; simp
  have hbw : G.Adj b w := by rw [← G.mem_neighborFinset, ← hab.2, hNa]; simp
  constructor
  · rintro rfl
    exact htf {a, y, w} (is3Clique_triple_iff.2 ⟨hya.symm, haw, hyc⟩)
  · intro hwc
    have hNc : G.neighborFinset c = {y, y', w} :=
      nbhd_eq_of_sub G hcub hyy' hyw hy'w hyc.symm hy'c.symm hwc.symm
    exact no_three_twins G hconn hcub hK (u := a) (v := b) (w := c) hab ⟨hac, hNa.trans hNc.symm⟩
      ⟨hbc, (hab.2.symm.trans hNa).trans hNc.symm⟩

/-- (c) A vertex has at most three neighbours, so it cannot be adjacent to both vertices of two
disjoint twin pairs. -/
theorem twin_ports_disjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) {x y y' z z' : V} (hy : IsTwin G y y') (hz : IsTwin G z z')
    (h1 : y ≠ z) (h2 : y ≠ z') (h3 : y' ≠ z) (h4 : y' ≠ z')
    (ay : G.Adj x y) (ay' : G.Adj x y') (az : G.Adj x z) (az' : G.Adj x z') : False := by
  have hsub : ({y, y', z, z'} : Finset V) ⊆ G.neighborFinset x := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simpa
  have hc := Finset.card_le_card hsub
  rw [G.card_neighborFinset_eq_degree, hcub x] at hc
  have h4' : ({y, y', z, z'} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hy.1, h1, h2]),
      Finset.card_insert_of_notMem (by simp [h3, h4]), Finset.card_pair hz.1]
  omega

end IdentifyingCodeEquality

#print axioms IdentifyingCodeEquality.exists_max_cut
#print axioms IdentifyingCodeEquality.cut2_eq
#print axioms IdentifyingCodeEquality.cut2_flip
#print axioms IdentifyingCodeEquality.row_eq
#print axioms IdentifyingCodeEquality.deg_sum
#print axioms IdentifyingCodeEquality.card_internal_le_one
#print axioms IdentifyingCodeEquality.bad_has_good_cross_neighbour
#print axioms IdentifyingCodeEquality.flip_formula
#print axioms IdentifyingCodeEquality.isMaxCut_of_eq
#print axioms IdentifyingCodeEquality.same_of_bad
#print axioms IdentifyingCodeEquality.same_of_good
#print axioms IdentifyingCodeEquality.not_two_own
#print axioms IdentifyingCodeEquality.not_triangle
#print axioms IdentifyingCodeEquality.twins_good_same_side
#print axioms IdentifyingCodeEquality.at_most_one_bad_port
#print axioms IdentifyingCodeEquality.type2_common_nbr_good
#print axioms IdentifyingCodeEquality.iff_aux
#print axioms IdentifyingCodeEquality.square_third_nbr_good
#print axioms IdentifyingCodeEquality.iff_xx
#print axioms IdentifyingCodeEquality.iff_ix
#print axioms IdentifyingCodeEquality.iff_xi
#print axioms IdentifyingCodeEquality.ne_of_side
#print axioms IdentifyingCodeEquality.side_flip_in_out
#print axioms IdentifyingCodeEquality.side_flip_out_out
#print axioms IdentifyingCodeEquality.nbr_eq_three
#print axioms IdentifyingCodeEquality.square_flip_eq
#print axioms IdentifyingCodeEquality.square_third_nbr_not_square_good
#print axioms IdentifyingCodeEquality.square_third_nbrs_ne
#print axioms IdentifyingCodeEquality.type2_no_third
#print axioms IdentifyingCodeEquality.bad_port_not_type2
#print axioms IdentifyingCodeEquality.IsIdentifyingCode.mono
#print axioms IdentifyingCodeEquality.closedNbhd_mem
#print axioms IdentifyingCodeEquality.two_le_cross
#print axioms IdentifyingCodeEquality.exists_nbr_in_side
#print axioms IdentifyingCodeEquality.side_trace_nonempty
#print axioms IdentifyingCodeEquality.trace_key
#print axioms IdentifyingCodeEquality.no_mixed_collision
#print axioms IdentifyingCodeEquality.side_code_collision
#print axioms IdentifyingCodeEquality.double_block_code
#print axioms IdentifyingCodeEquality.neighborFinset_eq_of_adj
#print axioms IdentifyingCodeEquality.trace_replace_eq
#print axioms IdentifyingCodeEquality.outside_trace_eq
#print axioms IdentifyingCodeEquality.double_block_code_of_adj
#print axioms IdentifyingCodeEquality.side_code_collision_of_maxCut
#print axioms IdentifyingCodeEquality.side_trace_nonempty_of_maxCut
#print axioms IdentifyingCodeEquality.single_block_repair
#print axioms IdentifyingCodeEquality.exists_small_hitting
#print axioms IdentifyingCodeEquality.K33_exists_code_card_four
#print axioms IdentifyingCodeEquality.K33_code_card_ge_four
#print axioms IdentifyingCodeEquality.nbhd_eq_three
#print axioms IdentifyingCodeEquality.distinct_of_card3
#print axioms IdentifyingCodeEquality.nbhd_eq_of_sub
#print axioms IdentifyingCodeEquality.no_three_twins
#print axioms IdentifyingCodeEquality.double_block_shape
#print axioms IdentifyingCodeEquality.twin_ports_disjoint
