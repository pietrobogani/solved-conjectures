import Hmps.Defs

/-!
# HMPS Problem 3.14, eight-question game: the game and convention tests

Sources: Helton, Meyer, Paulsen, Satriano, New York J. Math. 25 (2019), pp. 330-331, 336-341
(definitions in `Hmps.Defs`).

The variables are involutions `X₁, X₂, Z₁, Z₂` and products `X₁X₂, Z₁Z₂, X₁Z₂, X₂Z₁, Y` of them,
which are involutions, projections `P, b, d`, and an involution `x`. For an involution `u` let
`u^± = (1 ± u)/2`. The game has the following eight questions. The answers to a question are the
joint values of its variables allowed by its condition, and two questions are compared on their
common variables.

| question | variables | condition | answers |
|---|---|---|---|
| 1 | `X₁, X₂, X₁X₂, P` | `X₁X₂` is the product of `X₁, X₂`; `P ≤ X₁^+` | 6 |
| 2 | `Z₂, Z₁, Z₁Z₂` | `Z₁Z₂` is the product of `Z₂, Z₁` | 4 |
| 3 | `X₁Z₂, X₂Z₁, Y` | `Y` is the product of `X₁Z₂, X₂Z₁` | 4 |
| 4 | `X₁, Z₂, X₁Z₂, b` | `X₁Z₂` is the product of `X₁, Z₂` | 8 |
| 5 | `X₂, Z₁, X₂Z₁, b, x` | `X₂Z₁` is the product of `X₂, Z₁`; `x = (1 − 2bZ₁^-)X₂` | 8 |
| 6 | `X₁X₂, Z₁Z₂, Y` | the product of the three is `−1` | 4 |
| 7 | `P, Z₂, d` | `dZ₂^+ = PZ₂^+`, `dPZ₂^- = 0` | 5 |
| 8 | `x, d` | none | 4 |

Question `k` of the table is `k - 1 : Fin 8`, and the comments number the questions as the table does.
The common answer set is `Fin 8`, and an answer beyond those of the question (inadmissible) wins only
against itself, so its projection is `0` in the algebra of the game.
-/

namespace Hmps.Small

open Hmps.Published (Alg e SynchronousGame hereditarySubspace sum_e isStarProjection_e)

/-! ## The game -/

/-- The variables of the table. `XX = X₁X₂`, `ZZ = Z₁Z₂`, `XZ = X₁Z₂`, `ZX = X₂Z₁`.
`P`, `b`, `d` are projections, all others are involutions. -/
inductive Var | X1 | X2 | XX | Z1 | Z2 | ZZ | XZ | ZX | Y | P | b | x | d
  deriving DecidableEq

open Var

/-- The variables of each question, second column of the table. -/
def vars : Fin 8 → List Var :=
  ![[X1, X2, XX, P], [Z2, Z1, ZZ], [XZ, ZX, Y], [X1, Z2, XZ, b],
    [X2, Z1, ZX, b, x], [XX, ZZ, Y], [P, Z2, d], [x, d]]

local notation "T" => true
local notation "F" => false

/-- The admissible answers of each question: joint values of its variables, in the order of
`vars`. `T` is the value `1`, of an involution or a projection. `F` is `-1` for an involution
and `0` for a projection. `table_eq` below: these are all joint values that satisfy the
condition in the third column of the table. -/
def table : Fin 8 → List (List Bool) :=
  ![[[T,T,T,T], [T,T,T,F], [T,F,F,T], [T,F,F,F], [F,T,F,F], [F,F,T,F]],
    [[T,T,T], [T,F,F], [F,T,F], [F,F,T]],
    [[T,T,T], [T,F,F], [F,T,F], [F,F,T]],
    [[T,T,T,T], [T,T,T,F], [T,F,F,T], [T,F,F,F],
      [F,T,F,T], [F,T,F,F], [F,F,T,T], [F,F,T,F]],
    [[T,T,T,T,T], [T,T,T,F,T], [T,F,F,T,F], [T,F,F,F,T],
      [F,T,F,T,F], [F,T,F,F,F], [F,F,T,T,T], [F,F,T,F,F]],
    [[T,T,F], [T,F,T], [F,T,T], [F,F,F]],
    [[T,T,T], [T,F,F], [F,T,F], [F,F,T], [F,F,F]],
    [[T,T], [T,F], [F,T], [F,F]]]

/-- The answer `a` is one of the listed answers of question `q`. -/
def admissible (q a : Fin 8) : Bool := decide (a.val < (table q).length)

/-- The value of the variable `X` in the answer `a` to question `q`. It is `none` if `X` does not
occur in `q` or `a` is not admissible. -/
def val (q a : Fin 8) (X : Var) : Option Bool :=
  (table q)[a.val]?.bind fun r => ((vars q).zip r).lookup X

/-- On equal questions: equal answers win, admissible or not, as HMPS require. On different
questions: both answers must be admissible and agree on all common variables. -/
def rule (v w a b : Fin 8) : Bool :=
  if v = w then decide (a = b)
  else admissible v a && admissible w b &&
    (vars v).all fun X => !(vars w).contains X || val v a X == val w b X

/-- The game of the table, with questions `Fin 8` and the one answer set `Fin 8`. -/
def game : SynchronousGame (Fin 8) 8 where
  rule := rule
  sync v a b h := by simp [rule, h]
  sync_self v a := by simp [rule]

noncomputable section

/-! ## The elements -/

/-- The sum of the `e_{q,a}` over the admissible answers `a` in which `X` has the value `t`. -/
def proj (q : Fin 8) (X : Var) (t : Bool) : Alg (Fin 8) 8 :=
  ∑ a with val q a X = some t, e q a

/-- `w = P(1 - b)`, with `P` read in question 1 and `1 - b` in question 4. -/
def w : Alg (Fin 8) 8 := proj 0 P true * proj 3 b false

/-- One product of two generators, `e_{1,a} e_{4,c}` with `a = (X₁, X₂, X₁X₂, P) = (1, 1, 1, 1)`
and `c = (X₁, Z₂, X₁Z₂, b) = (1, 1, 1, 0)`. -/
def word : Alg (Fin 8) 8 := e 0 0 * e 3 1

/-! ## Convention tests -/

/-! ### The table against its conditions -/

/-- The value of an involution. -/
def sg (t : Bool) : ℤ := if t then 1 else -1

/-- The value of a projection. -/
def pr (t : Bool) : ℤ := if t then 1 else 0

/-- Third column of the table, written with the numbers `±1` and `0, 1`. `u^± = (1 ± u)/2`. -/
def Cond (s : Var → Bool) : Fin 8 → Bool :=
  ![sg (s X1) * sg (s X2) = sg (s XX) ∧ pr (s P) ≤ pr (s X1),
    sg (s Z2) * sg (s Z1) = sg (s ZZ),
    sg (s XZ) * sg (s ZX) = sg (s Y),
    sg (s X1) * sg (s Z2) = sg (s XZ),
    sg (s X2) * sg (s Z1) = sg (s ZX) ∧ sg (s x) = (1 - 2 * pr (s b) * pr (!s Z1)) * sg (s X2),
    sg (s XX) * sg (s ZZ) * sg (s Y) = -1,
    pr (s d) * pr (s Z2) = pr (s P) * pr (s Z2) ∧ pr (s d) * pr (s P) * pr (!s Z2) = 0,
    true]

/-- All rows of length `n`. -/
def rows : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (rows n).map (true :: ·) ++ (rows n).map (false :: ·)

/-- The table is exactly the list of joint values that satisfy the conditions. -/
theorem table_eq : ∀ q, table q = (rows (vars q).length).filter fun r =>
    Cond (fun X => (((vars q).zip r).lookup X).getD false) q := by decide +kernel

theorem card_answers :
    (List.finRange 8).map (fun q => (table q).length) = [6, 4, 4, 8, 8, 4, 5, 4] := by decide

theorem table_nodup : ∀ q, (table q).Nodup := by decide +kernel

/-- A value exists exactly for the variables of the question in admissible answers. -/
theorem val_isSome : ∀ q a, ∀ X ∈ [X1, X2, XX, Z1, Z2, ZZ, XZ, ZX, Y, P, b, x, d],
    (val q a X).isSome = (admissible q a && (vars q).contains X) := by decide +kernel

/-! ### The rule -/

/-- Number of quadruples in `Fin 8 ^ 4` with a property. -/
def count (f : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Bool) : ℕ :=
  ((List.finRange 8).map fun v => ((List.finRange 8).map fun w => ((List.finRange 8).map fun a =>
    (List.finRange 8).countP fun b => f v w a b).sum).sum).sum

/-- There are 694 forbidden ordered products among admissible answers, equal questions included. -/
theorem card_forbidden :
    count (fun v w a b => admissible v a && admissible w b && !rule v w a b) = 694 := by
  decide +kernel

/-- The common variables of two different questions, listed by hand from the table. -/
def shared : List (Fin 8 × Fin 8 × Var) :=
  [(0, 3, X1), (0, 4, X2), (0, 5, XX), (0, 6, P), (1, 3, Z2), (1, 4, Z1), (1, 5, ZZ), (1, 6, Z2),
    (2, 3, XZ), (2, 4, ZX), (2, 5, Y), (3, 4, b), (3, 6, Z2), (4, 7, x), (6, 7, d)]

theorem rule_eq_shared : ∀ v w a b, v < w → rule v w a b = (admissible v a && admissible w b &&
    shared.all fun s => !(s.1 == v && s.2.1 == w) || val v a s.2.2 == val w b s.2.2) := by
  decide +kernel

theorem rule_symm : ∀ v w a b, rule v w a b = rule w v b a := by decide +kernel

/-- Both halves of HMPS's condition on equal questions, for all eight answers. -/
theorem rule_self (v a b : Fin 8) : game.rule v v a b = decide (a = b) := by simp [game, rule]

/-- An inadmissible answer loses against every answer to every other question. -/
theorem rule_inadmissible {v w a : Fin 8} (h : v ≠ w) (ha : admissible v a = false) (b : Fin 8) :
    game.rule v w a b = false := by simp [game, rule, h, ha]

/-- Questions 1 to 6 contain the magic square. -/
theorem square : ∀ a₀ a₃, rule 0 3 a₀ a₃ = true → ∀ a₄, rule 0 4 a₀ a₄ = true →
    ∀ a₁, rule 1 3 a₁ a₃ = true → rule 1 4 a₁ a₄ = true →
    ∀ a₂, rule 2 3 a₂ a₃ = true → rule 2 4 a₂ a₄ = true →
    ∀ a₅, rule 0 5 a₀ a₅ = true → rule 1 5 a₁ a₅ = true → rule 2 5 a₂ a₅ = false := by
  decide +kernel

/-- No perfect deterministic strategy (HMPS p. 332). -/
theorem no_deterministic (h k : Fin 8 → Fin 8) : ¬ ∀ v w, game.rule v w (h v) (k w) = true := by
  intro H
  obtain rfl : h = k := funext fun v => by simpa [rule_self] using H v v
  have := square _ _ (H 0 3) _ (H 0 4) _ (H 1 3) (H 1 4) _ (H 2 3) (H 2 4) _ (H 0 5) (H 1 5)
  exact Bool.false_ne_true (this.symm.trans (H 2 5))

/-! ### The ideal -/

theorem sum_mem_ideal {ι : Type*} (s : Finset ι) (f : ι → Alg (Fin 8) 8)
    (h : ∀ i ∈ s, f i ∈ game.ideal) : ∑ i ∈ s, f i ∈ game.ideal :=
  Finset.sum_induction _ (· ∈ game.ideal) (fun _ _ => game.ideal.add_mem) game.ideal.zero_mem h

theorem gen_mem {v w a b : Fin 8} (h : rule v w a b = false) : e v a * e w b ∈ game.ideal :=
  game.isLeast_ideal.1.1 ⟨v, w, a, b, h, rfl⟩

/-- Inadmissible answers vanish in the algebra of the game. So it is the algebra of the game
with the unequal answer sets of the table. -/
theorem e_mem_ideal {q a : Fin 8} (h : admissible q a = false) : e q a ∈ game.ideal := by
  obtain ⟨r, hr⟩ := exists_ne q
  rw [← mul_one (e q a), ← sum_e r, Finset.mul_sum]
  exact sum_mem_ideal _ _ fun b _ => gen_mem (rule_inadmissible hr.symm h b)

/-- A variable is the same element of the algebra in all questions that contain it. -/
theorem proj_sub_proj_mem {q r : Fin 8} (h : q ≠ r) {X : Var} (hq : X ∈ vars q) (hr : X ∈ vars r)
    (t : Bool) : proj q X t - proj r X t ∈ game.ideal := by
  have h1 : proj q X t = ∑ a, ∑ c, if val q a X = some t then e q a * e r c else 0 := by
    rw [proj, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · rw [← Finset.mul_sum, sum_e, mul_one]
    · simp
  have h2 : proj r X t = ∑ a, ∑ c, if val r c X = some t then e q a * e r c else 0 := by
    rw [proj, Finset.sum_filter, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · rw [← Finset.sum_mul, sum_e, one_mul]
    · simp
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine sum_mem_ideal _ _ fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine sum_mem_ideal _ _ fun c _ => ?_
  cases hac : rule q r a c
  · have := gen_mem hac
    split_ifs <;> simp [this, game.ideal.zero_mem, game.ideal.neg_mem]
  · have : val q a X = val r c X := by
      simp only [rule, if_neg h, Bool.and_eq_true, List.all_eq_true] at hac
      simpa [hr] using hac.2 X hq
    rw [this, sub_self]
    exact game.ideal.zero_mem

/-! ### The elements -/

theorem P_eq : proj 0 P true = e 0 0 + e 0 2 := by
  rw [proj, show (Finset.univ.filter fun a => val 0 a P = some true) = {0, 2} by decide +kernel]
  simp

theorem not_b_eq : proj 3 b false = e 3 1 + (e 3 3 + (e 3 5 + e 3 7)) := by
  rw [proj, show (Finset.univ.filter fun a => val 3 a b = some false) = {1, 3, 5, 7} by
    decide +kernel]
  simp

/-- The second factor of `w` is `1 - b`, exactly and not only modulo the ideal. -/
theorem not_b_eq_one_sub : proj 3 b false = 1 - proj 3 b true := by
  rw [eq_sub_iff_add_eq, ← sum_e 3, proj, proj, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : ∀ a, val 3 a b = some true ∨ val 3 a b = some false := by decide +kernel
  rcases this a with h | h <;> simp [h]

theorem w_eq : w = proj 0 P true * (1 - proj 3 b true) := by rw [w, not_b_eq_one_sub]

/-- The values in the two letters of `word`. -/
theorem word_values : [X1, X2, XX, P].map (val 0 0) = [some true, some true, some true, some true] ∧
    [X1, Z2, XZ, b].map (val 3 1) = [some true, some true, some true, some false] := by decide

/-- `word = e_{1,a} w e_{4,c}` in the algebra of the game, so `w ∈ I^c` gives `word ∈ I^c`. -/
theorem word_sub_mem : word - e 0 0 * w * e 3 1 ∈ game.ideal := by
  let π := game.ideal.ringCon.mk'
  have hπ (y : Alg (Fin 8) 8) : π y = 0 ↔ y ∈ game.ideal := by
    rw [TwoSidedIdeal.mem_iff]
    exact game.ideal.ringCon.eq
  have h0 (q a c : Fin 8) (h : a ≠ c) : π (e q a) * π (e q c) = 0 := by
    rw [← map_mul, hπ]
    exact gen_mem (game.sync q a c h)
  have h1 (q a : Fin 8) : π (e q a) * π (e q a) = π (e q a) := by
    rw [← map_mul, (isStarProjection_e q a).isIdempotentElem.eq]
  rw [← hπ, map_sub, word, w, P_eq, not_b_eq]
  simp only [map_mul, map_add, mul_add, add_mul, ← mul_assoc, h1, h0 0 0 2 (by decide), zero_mul,
    add_zero]
  simp only [mul_assoc, h1, h0 3 3 1 (by decide), h0 3 5 1 (by decide), h0 3 7 1 (by decide),
    mul_zero, add_zero, sub_self]

end

end Hmps.Small
