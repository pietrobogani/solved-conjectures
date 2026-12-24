import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sym

/-!
The graph with 99 vertices and 246 edges, copied literally from
`checks/small_graph.json` (vertex numbering unchanged).
-/

namespace Hmps

set_option maxRecDepth 8000 in
/-- The edge list, each edge once. -/
def edges : List (Fin 99 × Fin 99) :=
  [(0, 1), (0, 2), (0, 4), (0, 7), (0, 10), (0, 13), (0, 17), (0, 21), (0, 24), (0, 27), (0, 30),
   (0, 34), (0, 38), (0, 41), (0, 44), (0, 47), (0, 51), (0, 61), (0, 64), (0, 68), (0, 73),
   (0, 76), (0, 80), (0, 83), (0, 88), (0, 92), (0, 95), (1, 2), (1, 5), (1, 8), (1, 11), (1, 14),
   (1, 18), (1, 22), (1, 25), (1, 28), (1, 31), (1, 35), (1, 39), (1, 42), (1, 45), (1, 48),
   (1, 52), (1, 62), (1, 65), (1, 69), (1, 74), (1, 77), (1, 81), (1, 84), (1, 89), (1, 93),
   (1, 96), (2, 6), (2, 9), (2, 12), (2, 15), (2, 19), (2, 23), (2, 26), (2, 29), (2, 32),
   (2, 36), (2, 40), (2, 43), (2, 46), (2, 49), (2, 53), (2, 63), (2, 66), (2, 70), (2, 75),
   (2, 78), (2, 82), (2, 85), (2, 90), (2, 94), (2, 97), (3, 6), (3, 7), (3, 11), (3, 14), (4, 5),
   (4, 6), (4, 7), (4, 16), (4, 57), (5, 6), (6, 56), (6, 86), (7, 8), (7, 9), (7, 56), (7, 86),
   (8, 9), (8, 72), (8, 79), (9, 16), (9, 57), (10, 11), (10, 12), (10, 84), (11, 12), (11, 16),
   (11, 54), (11, 55), (11, 60), (13, 14), (13, 15), (13, 17), (13, 58), (14, 15), (15, 59),
   (16, 18), (17, 18), (17, 19), (17, 59), (18, 19), (19, 58), (20, 23), (20, 24), (20, 28),
   (20, 31), (21, 22), (21, 23), (21, 24), (21, 33), (21, 55), (21, 91), (22, 23), (23, 54),
   (23, 71), (23, 87), (24, 25), (24, 26), (24, 54), (24, 71), (24, 87), (25, 26), (26, 33),
   (26, 55), (26, 91), (27, 28), (27, 29), (28, 29), (28, 33), (28, 58), (28, 59), (30, 31),
   (30, 32), (30, 34), (31, 32), (31, 56), (32, 67), (33, 35), (34, 35), (34, 36), (34, 67),
   (34, 69), (35, 36), (35, 57), (37, 40), (37, 41), (37, 45), (37, 48), (38, 39), (38, 40),
   (38, 41), (38, 50), (39, 40), (39, 55), (41, 42), (41, 43), (42, 43), (42, 54), (43, 50),
   (44, 45), (44, 46), (45, 46), (45, 50), (45, 56), (45, 57), (47, 48), (47, 49), (47, 51),
   (48, 49), (48, 59), (50, 52), (51, 52), (51, 53), (52, 53), (52, 58), (60, 63), (60, 64),
   (61, 62), (61, 63), (61, 64), (62, 63), (64, 65), (64, 66), (65, 66), (65, 67), (67, 69),
   (68, 69), (68, 70), (68, 73), (68, 79), (69, 70), (69, 71), (70, 72), (72, 73), (72, 77),
   (73, 74), (73, 75), (74, 75), (75, 79), (76, 77), (76, 78), (76, 80), (76, 98), (77, 78),
   (79, 81), (80, 81), (80, 82), (81, 82), (82, 98), (83, 84), (83, 85), (84, 85), (84, 86),
   (84, 87), (84, 91), (87, 89), (88, 89), (88, 90), (88, 95), (89, 90), (89, 98), (91, 93),
   (92, 93), (92, 94), (93, 94), (93, 95), (95, 96), (95, 97), (96, 97)]

/-- Kernel check, linear in the list: each pair is increasing and the codes `99 * a + b` increase. -/
def sortedFrom : ℕ → List (Fin 99 × Fin 99) → Bool
  | _, [] => true
  | k, p :: l => Nat.blt p.1.val p.2.val && Nat.ble k (p.1.val * 99 + p.2.val) &&
      sortedFrom (p.1.val * 99 + p.2.val + 1) l

theorem of_sortedFrom : ∀ (l : List (Fin 99 × Fin 99)) (k : ℕ), sortedFrom k l = true →
    (∀ p ∈ l, p.1.val < p.2.val ∧ k ≤ p.1.val * 99 + p.2.val) ∧ l.Nodup
  | [], _, _ => ⟨by simp, List.nodup_nil⟩
  | q :: l, k, h => by
    simp only [sortedFrom, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨ih, nd⟩ := of_sortedFrom l _ h3
    refine ⟨fun p hp => ?_, List.nodup_cons.2 ⟨fun hq => ?_, nd⟩⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨h1, h2⟩
      · exact ⟨(ih p hp).1, by have := (ih p hp).2; omega⟩
    · have := (ih q hq).2; omega

theorem edges_sorted : sortedFrom 0 edges = true := by decide +kernel

theorem edges_lt : ∀ p ∈ edges, p.1.val < p.2.val := fun p hp =>
  ((of_sortedFrom _ _ edges_sorted).1 p hp).1

theorem edges_sym2_nodup : (edges.map fun p => s(p.1, p.2)).Nodup := by
  refine (of_sortedFrom _ _ edges_sorted).2.map_on ?_
  rintro ⟨a, b⟩ hp ⟨c, d⟩ hq e
  rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · have x := edges_lt _ hp
    have y := edges_lt _ hq
    subst h1 h2
    exact absurd (Nat.lt_trans x y) (Nat.lt_irrefl _)

def graph : SimpleGraph (Fin 99) where
  Adj v w := (v, w) ∈ edges ∨ (w, v) ∈ edges
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun v h => Nat.lt_irrefl v.val (edges_lt (v, v) (h.elim id id))⟩

instance : DecidableRel graph.Adj := fun v w =>
  inferInstanceAs (Decidable ((v, w) ∈ edges ∨ (w, v) ∈ edges))

theorem graph_card_edges : graph.edgeFinset.card = 246 := by
  have h : graph.edgeFinset = (edges.map fun p => s(p.1, p.2)).toFinset := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, List.mem_toFinset,
        List.mem_map, Sym2.eq_iff]
      constructor
      · rintro (h | h)
        · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨⟨c, d⟩, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl h
        · exact Or.inr h
  have hl : edges.length = 246 := by decide +kernel
  rw [h, List.toFinset_card_of_nodup edges_sym2_nodup, List.length_map, hl]

end Hmps
