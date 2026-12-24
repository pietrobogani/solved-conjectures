import Hmps.Small.Game
import Hmps.Criterion
import Hmps.Dual
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
The model for the eight-question game, in `M_8` over the dual numbers.

Each of the thirteen variables is given by an explicit integer matrix `N X`, four times its
projection. They commute inside each question, and the joint values outside the table contain a
product which vanishes.  A strategy follows from these facts alone.
-/

namespace Hmps.Small.Model

open Matrix TrivSqZeroExt Var

/-! ### Strategies from commuting idempotents -/

section Literals

variable {R : Type*} [Ring R] (π : Var → R)

/-- `π X` if the value is `true`, and `1 - π X` if it is `false`. -/
def lit (l : Var × Bool) : R := if l.2 then π l.1 else 1 - π l.1

def prodL (L : List (Var × Bool)) : R := (L.map (lit π)).prod

/-- The variables of `L` commute pairwise. -/
def Comm (L : List (Var × Bool)) : Prop := ∀ l ∈ L, ∀ m ∈ L, Commute (π l.1) (π m.1)

variable {π} {L : List (Var × Bool)} (hi : ∀ X, π X * π X = π X) (hc : Comm π L)
include hc

lemma lit_commute {l m : Var × Bool} (hl : l ∈ L) (hm : m ∈ L) :
    Commute (lit π l) (lit π m) := by
  have h := hc l hl m hm
  unfold lit
  split_ifs
  exacts [h, (Commute.one_right _).sub_right h, (Commute.one_left _).sub_left h,
    (Commute.one_right _).sub_right ((Commute.one_left _).sub_left h)]

lemma lit_commute_prodL {l : Var × Bool} (hl : l ∈ L) : Commute (lit π l) (prodL π L) :=
  Commute.list_prod_right _ _ fun x hx => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
    exact lit_commute hc hl hm

include hi

omit hc in
lemma lit_idem (l : Var × Bool) : lit π l * lit π l = lit π l := by
  unfold lit
  split_ifs
  exacts [hi _, IsIdempotentElem.one_sub (hi _)]

lemma lit_mul_prodL : ∀ l ∈ L, lit π l * prodL π L = prodL π L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    intro l hl
    have hL : Comm π L := fun x hx y hy => hc x (.tail _ hx) y (.tail _ hy)
    change lit π l * (lit π a * prodL π L) = lit π a * prodL π L
    rcases List.mem_cons.1 hl with rfl | h
    · rw [← mul_assoc, lit_idem hi]
    · rw [← mul_assoc, (lit_commute hc hl (.head _)).eq, mul_assoc, ih hL l h]

lemma prodL_mul_prodL {c : List (Var × Bool)} (h : c ⊆ L) : prodL π c * prodL π L = prodL π L := by
  induction c with
  | nil => simp [prodL]
  | cons a c ih =>
    change lit π a * prodL π c * prodL π L = prodL π L
    rw [mul_assoc, ih (List.subset_of_cons_subset h), lit_mul_prodL hi hc a (h (.head _))]

/-- Two products which give some variable opposite values are orthogonal. -/
lemma prodL_orth {M : List (Var × Bool)} (hM : Comm π M) {l : Var × Bool} (hl : l ∈ L)
    (hl' : (l.1, !l.2) ∈ M) : prodL π L * prodL π M = 0 := by
  have h0 : lit π l * lit π (l.1, !l.2) = 0 := by
    obtain ⟨X, t⟩ := l
    cases t <;> simp [lit, mul_sub, sub_mul, hi]
  rw [← lit_mul_prodL hi hM _ hl', ← lit_mul_prodL hi hc l hl, (lit_commute_prodL hc hl).eq,
    mul_assoc, ← mul_assoc (lit π l), h0, zero_mul, mul_zero]

omit hi in
lemma prodL_star [StarRing R] (hs : ∀ X, star (π X) = π X) : star (prodL π L) = prodL π L := by
  have hl (l : Var × Bool) : IsSelfAdjoint (lit π l) := by
    unfold lit IsSelfAdjoint
    split_ifs <;> simp [hs]
  induction L with
  | nil => simp [prodL]
  | cons a L ih =>
    have hL : Comm π L := fun x hx y hy => hc x (.tail _ hx) y (.tail _ hy)
    have h : Commute (lit π a) (prodL π L) := Commute.list_prod_right _ _ fun x hx => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      exact lit_commute hc (.head _) (.tail _ hm)
    exact ((hl a).commute_iff (ih hL)).1 h

end Literals

/-- The products over all joint values of `vs` sum to `1`. -/
lemma sum_rows {R : Type*} [Ring R] (π : Var → R) (vs : List Var) :
    ((rows vs.length).map fun r => prodL π (vs.zip r)).sum = 1 := by
  induction vs with
  | nil => simp [rows, prodL]
  | cons X vs ih =>
    have h (t : Bool) : (((rows vs.length).map (t :: ·)).map fun r => prodL π ((X :: vs).zip r)).sum
        = lit π (X, t) := by
      rw [List.map_map]
      change ((rows vs.length).map fun r => lit π (X, t) * prodL π (vs.zip r)).sum = _
      rw [List.sum_map_mul_left, ih, mul_one]
    rw [List.length_cons, rows, List.map_append, List.sum_append, h, h]
    simp [lit]

/-! ### The thirteen variables -/

abbrev M2 := Matrix (Fin 2) (Fin 2) ℤ

/-- The Kronecker product of three `2 × 2` matrices. -/
def k (a b c : M2) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => a ⟨i / 4, by omega⟩ ⟨j / 4, by omega⟩ *
    b ⟨i / 2 % 2, by omega⟩ ⟨j / 2 % 2, by omega⟩ * c ⟨i % 2, by omega⟩ ⟨j % 2, by omega⟩

def I : M2 := !![1, 0; 0, 1]
def σx : M2 := !![0, 1; 1, 0]
def σz : M2 := !![1, 0; 0, -1]
/-- `J / 2 = (1 + σx) / 2`. -/
def J : M2 := !![1, 1; 1, 1]
/-- `f = (1 + σz) / 2`, and `g = 1 - f`. -/
def f : M2 := !![1, 0; 0, 0]
def g : M2 := !![0, 0; 0, 1]
def u : M2 := !![0, 1; 0, 0]

/-- A matrix without `ε` part, and an involution `v` turned into `4 (1 + v) / 2`. -/
def inv (v : Matrix (Fin 8) (Fin 8) ℤ) : DualNumber (Matrix (Fin 8) (Fin 8) ℤ) :=
  inl ((2 : ℤ) • (k I I I + v))

/-- Four times the projection of each variable. The first tensor factor carries `b = f` and
`e = f + ε σx`, so that `P = e ⊗ X₁⁺`; the other two carry the Pauli pairs `X₁, Z₁` and
`X₂, Z₂`. Further `x = D X₂` and `d = P Z₂⁺ + D P D Z₂⁻` with `D = 1 - 2 b Z₁⁻`. -/
def N : Var → DualNumber (Matrix (Fin 8) (Fin 8) ℤ)
  | X1 => inv (k I σx I)
  | X2 => inv (k I I σx)
  | XX => inv (k I σx σx)
  | Z1 => inv (k I σz I)
  | Z2 => inv (k I I σz)
  | ZZ => inv (k I σz σz)
  | XZ => inv (k I σx σz)
  | ZX => inv (k I σz σx)
  | Y => inv (k I (σx * σz) (σz * σx))
  | b => inl ((4 : ℤ) • k f I I)
  | x => inv (k I I σx - (2 : ℤ) • k f g σx)
  | P => inl ((2 : ℤ) • k f J I) + inr ((2 : ℤ) • k σx J I)
  | d => inl ((2 : ℤ) • (k f J f + k f !![1, -1; -1, 1] g)) +
      inr ((2 : ℤ) • (k σx J f + k u (σz * J) g + k uᵀ (J * σz) g))

/-- `4 π` or `4 (1 - π)`. -/
def lit4 (l : Var × Bool) : DualNumber (Matrix (Fin 8) (Fin 8) ℤ) :=
  if l.2 then N l.1 else inl ((4 : ℤ) • k I I I) - N l.1

/-- The product, without a final factor `1`, which would be costly for the kernel. -/
def mulAll : List (Var × Bool) → DualNumber (Matrix (Fin 8) (Fin 8) ℤ)
  | [] => 1
  | [l] => lit4 l
  | l :: L => lit4 l * mulAll L

/-- Minimal joint values which are excluded: their product vanishes. -/
def clauses : List (List (Var × Bool)) :=
  let T := true
  let F := false
  let parity (U V W : Var) (s : Bool) :=
    [[(U, T), (V, T), (W, !s)], [(U, T), (V, F), (W, s)], [(U, F), (V, T), (W, s)],
      [(U, F), (V, F), (W, !s)]]
  parity X1 X2 XX T ++ parity Z2 Z1 ZZ T ++ parity XZ ZX Y T ++ parity X1 Z2 XZ T ++
  parity X2 Z1 ZX T ++ parity XX ZZ Y F ++
  [[(P, T), (X1, F)],
   [(b, F), (X2, T), (x, F)], [(b, F), (X2, F), (x, T)],
   [(Z1, T), (X2, T), (x, F)], [(Z1, T), (X2, F), (x, T)],
   [(b, T), (Z1, F), (X2, T), (x, T)], [(b, T), (Z1, F), (X2, F), (x, F)],
   [(Z2, T), (P, T), (d, F)], [(Z2, T), (P, F), (d, T)], [(Z2, F), (P, T), (d, T)]]

/-! ### The finite checks -/

instance : DecidableEq (DualNumber (Matrix (Fin 8) (Fin 8) ℤ)) := fun s t =>
  decidable_of_iff (s.fst = t.fst ∧ s.snd = t.snd)
    ⟨fun h => TrivSqZeroExt.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

theorem N_idem : ∀ X ∈ [X1, X2, XX, Z1, Z2, ZZ, XZ, ZX, Y, P, b, x, d],
    N X * N X = (4 : ℤ) • N X := by decide +kernel

theorem N_symm : ∀ X ∈ [X1, X2, XX, Z1, Z2, ZZ, XZ, ZX, Y, P, b, x, d],
    (N X).fstᵀ = (N X).fst ∧ (N X).sndᵀ = (N X).snd := by decide +kernel

theorem N_comm : ∀ q, ∀ U ∈ vars q, ∀ V ∈ vars q, N U * N V = N V * N U := by decide +kernel

theorem clauses_zero : ∀ c ∈ clauses, mulAll c = 0 := by decide +kernel

/-- Every joint value outside the table contains a vanishing clause. -/
theorem clauses_cover : ∀ q, ∀ r ∈ rows (vars q).length,
    r ∈ table q ∨ ∃ c ∈ clauses, c ⊆ (vars q).zip r := by decide +kernel

theorem table_filter : ∀ q,
    table q = (rows (vars q).length).filter fun r => decide (r ∈ table q) := by decide +kernel

/-! ### Transfer to complex matrices -/

/-- Entrywise inclusion of the integers into `ℂ`. -/
noncomputable def φ : DualNumber (Matrix (Fin 8) (Fin 8) ℤ) →+*
    DualNumber (Matrix (Fin 8) (Fin 8) ℂ) :=
  let m := (Int.castRingHom ℂ).mapMatrix (m := Fin 8)
  { toFun := fun y => inl (m y.fst) + inr (m y.snd)
    map_one' := by ext1 <;> simp
    map_mul' := fun s t => by ext1 <;> simp
    map_zero' := by ext1 <;> simp
    map_add' := fun s t => by ext1 <;> simp }

@[simp] lemma fst_φ (y) : (φ y).fst = y.fst.map (Int.castRingHom ℂ) := by simp [φ]

@[simp] lemma snd_φ (y) : (φ y).snd = y.snd.map (Int.castRingHom ℂ) := by simp [φ]

noncomputable def π (X : Var) : DualNumber (Matrix (Fin 8) (Fin 8) ℂ) := (4 : ℂ)⁻¹ • φ (N X)

lemma all_vars (X : Var) : X ∈ [X1, X2, XX, Z1, Z2, ZZ, XZ, ZX, Y, P, b, x, d] := by
  cases X <;> decide

lemma π_idem (X : Var) : π X * π X = π X := by
  rw [π, smul_mul_smul_comm, ← map_mul, N_idem X (all_vars X), map_zsmul,
    ← Int.cast_smul_eq_zsmul ℂ, smul_smul]
  norm_num

lemma π_comm (q : Fin 8) (r : List Bool) : Comm π ((vars q).zip r) := fun l hl m hm => by
  have h := N_comm q _ (List.of_mem_zip hl).1 _ (List.of_mem_zip hm).1
  exact ((show Commute _ _ from h).map φ).smul_left _ |>.smul_right _

lemma π_star (X : Var) : star (π X) = π X := by
  have h := N_symm X (all_vars X)
  have key (M : Matrix (Fin 8) (Fin 8) ℤ) (hM : Mᵀ = M) :
      star (M.map (Int.castRingHom ℂ)) = M.map (Int.castRingHom ℂ) := by
    ext i j
    have : M j i = M i j := congrFun (congrFun hM i) j
    simp [this]
  have : star (φ (N X)) = φ (N X) := by
    ext1
    · simp only [Hmps.fst_star, fst_φ, key _ h.1]
    · simp only [Hmps.snd_star, snd_φ, key _ h.2]
  rw [π, star_smul, this]
  simp

lemma lit_π (l : Var × Bool) : lit π l = (4 : ℂ)⁻¹ • φ (lit4 l) := by
  unfold lit lit4 π
  split_ifs
  · rfl
  have h : φ (inl ((4 : ℤ) • k I I I)) = (4 : ℂ) • 1 := by
    have h4 : (inl ((4 : ℤ) • k I I I) : DualNumber (Matrix (Fin 8) (Fin 8) ℤ)) = (4 : ℤ) • 1 := by
      decide +kernel
    rw [h4, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℂ]
    norm_num
  rw [map_sub, h, smul_sub, smul_smul]
  norm_num

lemma prodL_π : ∀ L, prodL π L = (4 : ℂ)⁻¹ ^ L.length • φ (mulAll L)
  | [] => by simp [prodL, mulAll]
  | [l] => by simp [prodL, mulAll, lit_π]
  | l :: m :: L => by
    change lit π l * prodL π (m :: L) = _
    rw [prodL_π (m :: L), lit_π, smul_mul_smul_comm, ← map_mul, ← pow_succ']
    rfl

/-! ### The strategy -/

/-- The literals of the answer `a` to question `q`. -/
def lits (q a : Fin 8) : List (Var × Bool) := (vars q).zip ((table q)[a.val]?.getD [])

/-- The joint projection of the answer, and `0` for an inadmissible answer. -/
noncomputable def pModel (q a : Fin 8) : DualNumber (Matrix (Fin 8) (Fin 8) ℂ) :=
  if admissible q a then prodL π (lits q a) else 0

lemma lits_comm (q a) : Comm π (lits q a) := π_comm q _

/-- A forbidden pair of admissible answers gives some variable opposite values. -/
theorem clash : ∀ v w a b, rule v w a b = false → admissible v a = true →
    admissible w b = true → ∃ l ∈ lits v a, (l.1, !l.2) ∈ lits w b := by decide +kernel

lemma sum_pModel (q : Fin 8) : ∑ a, pModel q a = 1 := by
  set F := fun r => prodL π ((vars q).zip r)
  have h1 : ∑ a, pModel q a = ((table q).map F).sum := by
    unfold pModel lits admissible F
    fin_cases q <;> simp [Fin.sum_univ_eight, table, add_assoc]
  have h0 : ∀ r ∈ rows (vars q).length, r ∉ table q → F r = 0 := by
    intro r hr hn
    obtain ⟨c, hc, hsub⟩ := (clauses_cover q r hr).resolve_left hn
    have hz : prodL π c = 0 := by rw [prodL_π, clauses_zero c hc, map_zero, smul_zero]
    change prodL π _ = 0
    rw [← prodL_mul_prodL π_idem (π_comm q r) hsub, hz, zero_mul]
  have h2 : ∀ l : List (List Bool), (∀ r ∈ l, r ∉ table q → F r = 0) →
      ((l.filter fun r => decide (r ∈ table q)).map F).sum = (l.map F).sum := by
    intro l
    induction l with
    | nil => simp
    | cons r l ih =>
      intro h
      have ih := ih fun s hs => h s (.tail _ hs)
      by_cases hr : r ∈ table q
      · simp [hr, ih]
      · simp [hr, ih, h r (.head _) hr]
  calc ∑ a, pModel q a = ((table q).map F).sum := h1
    _ = (((rows (vars q).length).filter fun r => decide (r ∈ table q)).map F).sum := by
      rw [← table_filter q]
    _ = ((rows (vars q).length).map F).sum := h2 _ h0
    _ = 1 := sum_rows π (vars q)

theorem pModel_isStrategy : Hmps.Published.IsStrategy Hmps.Small.game pModel where
  idem q a := by
    unfold pModel
    split_ifs
    · exact prodL_mul_prodL π_idem (lits_comm q a) (List.Subset.refl _)
    · exact mul_zero _
  sum_one := sum_pModel
  zero v w a b h := by
    unfold pModel
    split_ifs with ha hb
    · obtain ⟨l, hl, hl'⟩ := clash v w a b h ha hb
      exact prodL_orth π_idem (lits_comm v a) (lits_comm w b) hl hl'
    all_goals simp

theorem pModel_star (q a : Fin 8) : star (pModel q a) = pModel q a := by
  unfold pModel
  split_ifs
  · exact prodL_star (lits_comm q a) π_star
  · exact star_zero _

/-! ### `w` and the word do not vanish -/

lemma value_lit : ∀ q a, ∀ X ∈ vars q, ∀ t, admissible q a = true →
    (if val q a X = some t then (X, t) else (X, !t)) ∈ lits q a := by decide +kernel

/-- The answers in which `X` has the value `t` sum to the projection of that value. -/
lemma sum_value (q : Fin 8) (X : Var) (t : Bool) (hX : X ∈ vars q) :
    ∑ a with val q a X = some t, pModel q a = lit π (X, t) := by
  have h0 : lit π (X, !t) * lit π (X, t) = 0 := by cases t <;> simp [lit, mul_sub, sub_mul, π_idem]
  have h (a : Fin 8) : pModel q a * lit π (X, t) = if val q a X = some t then pModel q a else 0 := by
    by_cases ha : admissible q a = true
    · have hm := value_lit q a X hX t ha
      have hc := lits_comm q a
      rw [pModel, if_pos ha]
      split_ifs at hm ⊢
      · rw [← (lit_commute_prodL hc hm).eq, lit_mul_prodL π_idem hc _ hm]
      · conv_lhs => rw [← lit_mul_prodL π_idem hc _ hm, (lit_commute_prodL hc hm).eq]
        rw [mul_assoc, h0, mul_zero]
    · have hv : val q a X = none := by
        have : (table q).length ≤ a.val := by simpa [admissible] using ha
        simp [val, List.getElem?_eq_none this]
      simp [pModel, ha, hv]
  rw [Finset.sum_filter, ← Finset.sum_congr rfl fun a _ => h a, ← Finset.sum_mul, sum_pModel,
    one_mul]

lemma smul_φ_ne_zero {c : ℂ} (hc : c ≠ 0) {y : DualNumber (Matrix (Fin 8) (Fin 8) ℤ)} (i j : Fin 8)
    (h : y.snd i j ≠ 0) : c • φ y ≠ 0 := by
  intro h0
  have h1 : c * (y.snd i j : ℂ) = 0 := by
    have e := congrArg (fun z : DualNumber (Matrix (Fin 8) (Fin 8) ℂ) => z.snd i j) h0
    simpa [TrivSqZeroExt.snd_smul, Matrix.smul_apply] using e
  exact h (Int.cast_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hc))

theorem pModel_w_ne_zero :
    (∑ a with val 0 a P = some true, pModel 0 a) *
      (∑ a with val 3 a b = some false, pModel 3 a) ≠ 0 := by
  rw [sum_value 0 P true (by decide), sum_value 3 b false (by decide), lit_π, lit_π,
    smul_mul_smul_comm, ← map_mul]
  exact smul_φ_ne_zero (by norm_num) 0 4 (by decide +kernel)

/-- `p_{1,a} = P X₂⁺` and `p_{4,c} = (1 - b) X₁⁺ Z₂⁺` for the two letters of the word. -/
lemma mulAll_word :
    mulAll (lits 0 0) = (64 : ℤ) • (inl (k f J J) + inr (k σx J J)) ∧
      mulAll (lits 3 1) = (128 : ℤ) • inl (k g J f) := by
  constructor <;> decide +kernel

theorem pModel_word_ne_zero : pModel 0 0 * pModel 3 1 ≠ 0 := by
  rw [pModel, pModel, if_pos (by decide), if_pos (by decide), prodL_π, prodL_π,
    smul_mul_smul_comm, ← map_mul, mulAll_word.1, mulAll_word.2]
  exact smul_φ_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
    0 4 (by decide +kernel)

end Hmps.Small.Model
