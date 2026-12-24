import Hmps.ModelData
import Hmps.Graph
import Hmps.Colouring
import Hmps.Dual
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
Obligation O6: the dimension-8 model over dual numbers.  The integer matrices of `Hmps.ModelData` (equal to
`8 * p`) are checked by `decide +kernel`, and the facts are transferred to complex matrices.
-/

namespace Hmps.Model

/-- Entry `c` of a sparse row. -/
def look (l : List (Fin 8 × Int)) (c : Fin 8) : Int :=
  l.foldr (fun q acc => if q.1 = c then q.2 + acc else acc) 0

/-- Row `r` of the `i`-th matrix, sparse. -/
def rowA (i r : Nat) : List (Fin 8 × Int) := (sparseA.getD i []).getD r []

def rowB (i r : Nat) : List (Fin 8 × Int) := (sparseB.getD i []).getD r []

/-- Row `r` of the `i`-th matrix, packed. -/
def pkA (i r : Nat) : Int := (packedA.getD i []).getD r 0

def pkB (i r : Nat) : Int := (packedB.getD i []).getD r 0

/-- A sparse row times a matrix given by packed rows. -/
def mulRow (l : List (Fin 8 × Int)) (p : Nat → Int) : Int :=
  l.foldr (fun q acc => q.2 * p q.1.val + acc) 0

/-- The base-65536 value of a row. -/
def enc (l : List (Fin 8 × Int)) : Int :=
  look l 0 + 65536 * (look l 1 + 65536 * (look l 2 + 65536 * (look l 3 + 65536 * (look l 4 +
    65536 * (look l 5 + 65536 * (look l 6 + 65536 * look l 7))))))

def all8 (p : Nat → Bool) : Bool := p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6 && p 7

def all8F (p : Fin 8 → Bool) : Bool := p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6 && p 7

/-- Packed rows agree with sparse rows, entries are bounded, and both parts are symmetric. -/
def dataAt (i : Nat) : Bool :=
  (all8 fun r => decide (pkA i r = enc (rowA i r)) && decide (pkB i r = enc (rowB i r))) &&
  all8F fun r => all8F fun c =>
    decide (-16 ≤ look (rowA i r.val) c) && decide (look (rowA i r.val) c ≤ 16) &&
    decide (-16 ≤ look (rowB i r.val) c) && decide (look (rowB i r.val) c ≤ 16) &&
    decide (look (rowA i r.val) c = look (rowA i c.val) r) &&
    decide (look (rowB i r.val) c = look (rowB i c.val) r)

def tab (v a : Nat) : Nat := (table.getD v []).getD a 0

def bit (i j : Nat) : Bool := mask.testBit (count * i + j)

def zeroAt (i j : Nat) : Bool := all8 fun r =>
  decide (mulRow (rowA i r) (pkA j) = 0) &&
  decide (mulRow (rowA i r) (pkB j) + mulRow (rowB i r) (pkA j) = 0)

def idemAt (i : Nat) : Bool := all8 fun r =>
  decide (mulRow (rowA i r) (pkA i) = 8 * pkA i r) &&
  decide (mulRow (rowA i r) (pkB i) + mulRow (rowB i r) (pkA i) = 8 * pkB i r)

def rowAt (v : Nat) : Bool := all8 fun r =>
  decide (pkA (tab v 0) r + pkA (tab v 1) r + pkA (tab v 2) r = 8 * 65536 ^ r) &&
  decide (pkB (tab v 0) r + pkB (tab v 1) r + pkB (tab v 2) r = 0)

def rowBitsAt (v : Nat) : Bool :=
  bit (tab v 0) (tab v 1) && bit (tab v 1) (tab v 0) && bit (tab v 0) (tab v 2) &&
  bit (tab v 2) (tab v 0) && bit (tab v 1) (tab v 2) && bit (tab v 2) (tab v 1)

def pairsAt (i : Nat) : Bool := (List.range count).all fun j => !bit i j || zeroAt i j

theorem data_check : (List.range count).all dataAt = true := by decide +kernel
theorem idem_check : (List.range count).all idemAt = true := by decide +kernel
theorem row_check : (List.range 99).all rowAt = true := by decide +kernel
theorem rowBits_check : (List.range 99).all rowBitsAt = true := by decide +kernel
theorem pairs_check0 : (List.range' 0 9).all pairsAt = true := by decide +kernel
theorem pairs_check1 : (List.range' 9 9).all pairsAt = true := by decide +kernel
theorem pairs_check2 : (List.range' 18 9).all pairsAt = true := by decide +kernel
theorem pairs_check3 : (List.range' 27 9).all pairsAt = true := by decide +kernel
theorem pairs_check4 : (List.range' 36 9).all pairsAt = true := by decide +kernel
theorem pairs_check5 : (List.range' 45 9).all pairsAt = true := by decide +kernel
theorem pairs_check6 : (List.range' 54 9).all pairsAt = true := by decide +kernel
theorem pairs_check7 : (List.range' 63 9).all pairsAt = true := by decide +kernel

theorem edge_check : Hmps.edges.all (fun p => (List.range 3).all fun a =>
    bit (tab p.1.val a) (tab p.2.val a) && bit (tab p.2.val a) (tab p.1.val a)) = true := by
  decide +kernel

theorem tab_check : (List.range 99).all (fun v => (List.range 3).all fun a =>
    decide (tab v a < count)) = true := by
  decide +kernel

/-! ### From the Boolean checks to integer matrices -/

lemma all8_iff {p : Nat → Bool} (h : all8 p = true) (r : Fin 8) : p r.val = true := by
  simp only [all8, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  fin_cases r <;> assumption

lemma all8F_iff {p : Fin 8 → Bool} (h : all8F p = true) (r : Fin 8) : p r = true := by
  simp only [all8F, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  fin_cases r <;> assumption

/-- The constant and `eps` parts of the `i`-th matrix, over `ℤ`. -/
def zA (i : Nat) : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun r c => look (rowA i r.val) c

def zB (i : Nat) : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun r c => look (rowB i r.val) c

/-- Balanced digits in base 65536 are unique. -/
lemma digits_zero : ∀ (n : Nat) (d : Fin n → ℤ), (∀ c, |d c| < 65536) →
    ∑ c, d c * 65536 ^ (c : Nat) = 0 → ∀ c, d c = 0 := by
  intro n
  induction n with
  | zero => exact fun _ _ _ c => c.elim0
  | succ n ih =>
    intro d hd h c
    have hs : ∑ c, d c * 65536 ^ (c : Nat)
        = d 0 + 65536 * ∑ c : Fin n, d c.succ * 65536 ^ (c : Nat) := by
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hs] at h
    have h0 : d 0 = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd (m := 65536) ?_ (hd 0)
      exact ⟨-∑ c : Fin n, d c.succ * 65536 ^ (c : Nat), by linear_combination h⟩
    have ht := ih (fun c => d c.succ) (fun c => hd _) (by omega)
    induction c using Fin.cases with
    | zero => exact h0
    | succ c => exact ht c

/-- The base-65536 value of row `r` of a matrix. -/
def val (M : Matrix (Fin 8) (Fin 8) ℤ) (r : Fin 8) : ℤ := ∑ c, M r c * 65536 ^ (c : Nat)

lemma val_add (M N : Matrix (Fin 8) (Fin 8) ℤ) (r) : val (M + N) r = val M r + val N r := by
  simp only [val, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma mat_zero {M : Matrix (Fin 8) (Fin 8) ℤ} (hb : ∀ r c, |M r c| < 65536)
    (h : ∀ r, val M r = 0) : M = 0 := by
  ext r c
  exact digits_zero 8 (M r) (hb r) (h r) c

lemma mulRow_eq (l : List (Fin 8 × Int)) (p : Nat → Int) :
    mulRow l p = ∑ k : Fin 8, look l k * p k.val := by
  induction l with
  | nil => simp [mulRow, look]
  | cons q l ih =>
    have h1 : mulRow (q :: l) p = q.2 * p q.1.val + mulRow l p := rfl
    have h2 : ∀ k, look (q :: l) k = (if q.1 = k then q.2 else 0) + look l k := by
      intro k
      show (if q.1 = k then q.2 + look l k else look l k) = _
      split <;> simp
    simp only [h1, ih, h2, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma mulRow_val (l : Matrix (Fin 8) (Fin 8) ℤ) (row : List (Fin 8 × Int)) (r : Fin 8)
    (M : Matrix (Fin 8) (Fin 8) ℤ) (p : Nat → Int) (hl : ∀ k, l r k = look row k)
    (hp : ∀ k : Fin 8, p k.val = val M k) : mulRow row p = val (l * M) r := by
  simp only [mulRow_eq, hp, val, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, ← hl]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma enc_eq (M : Matrix (Fin 8) (Fin 8) ℤ) (row : List (Fin 8 × Int)) (r : Fin 8)
    (h : ∀ k, M r k = look row k) : enc row = val M r := by
  simp only [val, Fin.sum_univ_eight, h, enc]
  norm_num
  ring

lemma data {i : Nat} (hi : i < count) :
    (∀ r : Fin 8, pkA i r.val = val (zA i) r ∧ pkB i r.val = val (zB i) r) ∧
    (∀ r c, |zA i r c| ≤ 16 ∧ |zB i r c| ≤ 16) ∧
    (zA i).transpose = zA i ∧ (zB i).transpose = zB i := by
  have h := List.all_eq_true.1 data_check i (List.mem_range.2 hi)
  simp only [dataAt, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have e : ∀ r c : Fin 8, ((((( -16 ≤ look (rowA i r.val) c ∧ look (rowA i r.val) c ≤ 16) ∧
      -16 ≤ look (rowB i r.val) c) ∧ look (rowB i r.val) c ≤ 16) ∧
      look (rowA i r.val) c = look (rowA i c.val) r) ∧
      look (rowB i r.val) c = look (rowB i c.val) r) := by
    intro r c
    have := all8F_iff (all8F_iff h2 r) c
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  refine ⟨fun r => ?_, fun r c => ?_, ?_, ?_⟩
  · have := all8_iff h1 r
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.trans (enc_eq _ _ _ fun _ => rfl), this.2.trans (enc_eq _ _ _ fun _ => rfl)⟩
  · exact ⟨abs_le.2 (e r c).1.1.1.1, abs_le.2 ⟨(e r c).1.1.1.2, (e r c).1.1.2⟩⟩
  · ext r c; exact (e c r).1.2
  · ext r c; exact (e c r).2

lemma mul_bound {X Y : Matrix (Fin 8) (Fin 8) ℤ} (hX : ∀ r c, |X r c| ≤ 16)
    (hY : ∀ r c, |Y r c| ≤ 16) (r c) : |(X * Y) r c| ≤ 2048 := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 256 fun k _ => ?_).trans (by simp)
  rw [abs_mul]
  exact mul_le_mul (hX _ _) (hY _ _) (abs_nonneg _) (by norm_num)

lemma z_zero {i j : Nat} (hi : i < count) (hj : j < count) (h : bit i j = true) :
    zA i * zA j = 0 ∧ zA i * zB j + zB i * zA j = 0 := by
  have hp : pairsAt i = true := by
    have h72 : count = 72 := rfl
    have key : ∀ s n, (List.range' s n).all pairsAt = true → s ≤ i → i < s + n → pairsAt i = true :=
      fun s n hc h1 h2 => List.all_eq_true.1 hc i (List.mem_range'_1.2 ⟨h1, h2⟩)
    rcases Nat.lt_or_ge i 9 with h1 | h1
    · exact key _ _ pairs_check0 (Nat.zero_le _) (by omega)
    rcases Nat.lt_or_ge i 18 with h2 | h2
    · exact key _ _ pairs_check1 h1 (by omega)
    rcases Nat.lt_or_ge i 27 with h3 | h3
    · exact key _ _ pairs_check2 h2 (by omega)
    rcases Nat.lt_or_ge i 36 with h4 | h4
    · exact key _ _ pairs_check3 h3 (by omega)
    rcases Nat.lt_or_ge i 45 with h5 | h5
    · exact key _ _ pairs_check4 h4 (by omega)
    rcases Nat.lt_or_ge i 54 with h6 | h6
    · exact key _ _ pairs_check5 h5 (by omega)
    rcases Nat.lt_or_ge i 63 with h7 | h7
    · exact key _ _ pairs_check6 h6 (by omega)
    exact key _ _ pairs_check7 h7 (by omega)
  have hz : zeroAt i j = true := by
    have := List.all_eq_true.1 hp j (List.mem_range.2 hj)
    simpa [h] using this
  have e : ∀ r : Fin 8, mulRow (rowA i r.val) (pkA j) = 0 ∧
      mulRow (rowA i r.val) (pkB j) + mulRow (rowB i r.val) (pkA j) = 0 := by
    intro r
    have := all8_iff hz r
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  have di := data hi
  have dj := data hj
  have bA := mul_bound (fun r c => (di.2.1 r c).1) (fun r c => (dj.2.1 r c).1)
  have bB := mul_bound (fun r c => (di.2.1 r c).1) (fun r c => (dj.2.1 r c).2)
  have bC := mul_bound (fun r c => (di.2.1 r c).2) (fun r c => (dj.2.1 r c).1)
  constructor
  · refine mat_zero (fun r c => (bA r c).trans_lt (by norm_num)) fun r => ?_
    rw [← mulRow_val (zA i) _ r (zA j) (pkA j) (fun _ => rfl) (fun k => (dj.1 k).1)]
    exact (e r).1
  · refine mat_zero (fun r c => ?_) fun r => ?_
    · rw [Matrix.add_apply]
      exact ((abs_add_le _ _).trans (add_le_add (bB r c) (bC r c))).trans_lt (by norm_num)
    rw [val_add, ← mulRow_val (zA i) _ r (zB j) (pkB j) (fun _ => rfl) (fun k => (dj.1 k).2),
      ← mulRow_val (zB i) _ r (zA j) (pkA j) (fun _ => rfl) (fun k => (dj.1 k).1)]
    exact (e r).2

lemma z_symIdem {i : Nat} (hi : i < count) :
    (zA i).transpose = zA i ∧ (zB i).transpose = zB i ∧
    zA i * zA i = (8 : ℤ) • zA i ∧ zA i * zB i + zB i * zA i = (8 : ℤ) • zB i := by
  have di := data hi
  have hs := List.all_eq_true.1 idem_check i (List.mem_range.2 hi)
  have e : ∀ r : Fin 8, mulRow (rowA i r.val) (pkA i) = 8 * pkA i r.val ∧
      mulRow (rowA i r.val) (pkB i) + mulRow (rowB i r.val) (pkA i) = 8 * pkB i r.val := by
    intro r
    have := all8_iff hs r
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  have bA := mul_bound (fun r c => (di.2.1 r c).1) (fun r c => (di.2.1 r c).1)
  have bB := mul_bound (fun r c => (di.2.1 r c).1) (fun r c => (di.2.1 r c).2)
  have bC := mul_bound (fun r c => (di.2.1 r c).2) (fun r c => (di.2.1 r c).1)
  have val8 : ∀ (M : Matrix (Fin 8) (Fin 8) ℤ) r, val ((-8 : ℤ) • M) r = -8 * val M r := by
    intro M r
    simp only [val, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have b8 : ∀ x : ℤ, |x| ≤ 16 → |(-8) * x| ≤ 128 := fun x hx => by
    rw [abs_mul]; norm_num; omega
  have back : ∀ X Y : Matrix (Fin 8) (Fin 8) ℤ, X + (-8 : ℤ) • Y = 0 → X = (8 : ℤ) • Y := by
    intro X Y h
    rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h
    exact h
  refine ⟨di.2.2.1, di.2.2.2, back _ _ ?_, back _ _ ?_⟩
  · refine mat_zero (fun r c => ?_) fun r => ?_
    · rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact ((abs_add_le _ _).trans (add_le_add (bA r c) (b8 _ (di.2.1 r c).1))).trans_lt (by norm_num)
    rw [val_add, val8, ← mulRow_val (zA i) _ r (zA i) (pkA i) (fun _ => rfl) (fun k => (di.1 k).1),
      ← (di.1 r).1, (e r).1]
    ring
  · refine mat_zero (fun r c => ?_) fun r => ?_
    · rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (bB r c) (bC r c))) (b8 _ (di.2.1 r c).2))).trans_lt (by norm_num)
    rw [val_add, val_add, val8,
      ← mulRow_val (zA i) _ r (zB i) (pkB i) (fun _ => rfl) (fun k => (di.1 k).2),
      ← mulRow_val (zB i) _ r (zA i) (pkA i) (fun _ => rfl) (fun k => (di.1 k).1),
      ← (di.1 r).2, (e r).2]
    ring

lemma tab_lt (v : Fin 99) (a : Fin 3) : tab v.val a.val < count := by
  have h := List.all_eq_true.1 tab_check v.val (List.mem_range.2 v.isLt)
  exact of_decide_eq_true (List.all_eq_true.1 h a.val (List.mem_range.2 a.isLt))

lemma z_sum (v : Fin 99) :
    ∑ a : Fin 3, zA (tab v.val a.val) = (8 : ℤ) • 1 ∧ ∑ a : Fin 3, zB (tab v.val a.val) = 0 := by
  have hv := List.all_eq_true.1 row_check v.val (List.mem_range.2 v.isLt)
  have e : ∀ r : Fin 8,
      pkA (tab v.val 0) r.val + pkA (tab v.val 1) r.val + pkA (tab v.val 2) r.val
        = 8 * 65536 ^ r.val ∧
      pkB (tab v.val 0) r.val + pkB (tab v.val 1) r.val + pkB (tab v.val 2) r.val = 0 := by
    intro r
    have := all8_iff hv r
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  have d0 := data (tab_lt v 0)
  have d1 := data (tab_lt v 1)
  have d2 := data (tab_lt v 2)
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at d0 d1 d2 ⊢
  have bound : ∀ x y z : ℤ, |x| ≤ 16 → |y| ≤ 16 → |z| ≤ 16 → |x + y + z| ≤ 48 := by
    intro x y z hx hy hz
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hx hy)) hz)).trans
      (by norm_num)
  have vone : ∀ r : Fin 8, val ((-8 : ℤ) • 1) r = -8 * 65536 ^ r.val := by
    intro r
    simp [val, Matrix.one_apply]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  constructor
  · have h : zA (tab v.val 0) + zA (tab v.val 1) + zA (tab v.val 2) + (-8 : ℤ) • 1 = 0 := by
      refine mat_zero (fun r c => ?_) fun r => ?_
      · have h1 := bound _ _ _ (d0.2.1 r c).1 (d1.2.1 r c).1 (d2.2.1 r c).1
        have h2 : |((-8 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)) r c| ≤ 8 := by
          rw [Matrix.smul_apply, Matrix.one_apply]; split <;> norm_num
        rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_apply]
        exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_lt (by norm_num)
      have := (e r).1
      rw [(d0.1 r).1, (d1.1 r).1, (d2.1 r).1] at this
      rw [val_add, val_add, val_add, vone]
      exact (by linear_combination this)
    rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h
    exact h
  · refine mat_zero (fun r c => ?_) fun r => ?_
    · rw [Matrix.add_apply, Matrix.add_apply]
      exact (bound _ _ _ (d0.2.1 r c).2 (d1.2.1 r c).2 (d2.2.1 r c).2).trans_lt (by norm_num)
    have := (e r).2
    rw [(d0.1 r).2, (d1.1 r).2, (d2.1 r).2] at this
    rw [val_add, val_add]
    exact this

lemma bit_row (v : Fin 99) {a b : Fin 3} (hab : a ≠ b) :
    bit (tab v.val a.val) (tab v.val b.val) = true := by
  have h := List.all_eq_true.1 rowBits_check v.val (List.mem_range.2 v.isLt)
  simp only [rowBitsAt, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | assumption

lemma bit_edge {v w : Fin 99} (h : Hmps.graph.Adj v w) (a : Fin 3) :
    bit (tab v.val a.val) (tab w.val a.val) = true := by
  have key : ∀ p ∈ Hmps.edges, bit (tab p.1.val a.val) (tab p.2.val a.val) = true ∧
      bit (tab p.2.val a.val) (tab p.1.val a.val) = true := by
    intro p hp
    have := List.all_eq_true.1 (List.all_eq_true.1 edge_check p hp) a.val (List.mem_range.2 a.isLt)
    simpa only [Bool.and_eq_true] using this
  rcases h with h | h
  · exact (key _ h).1
  · exact (key _ h).2

/-! ### Transfer to complex matrices -/

/-- `X / 8` as a complex matrix. -/
noncomputable def cm (X : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 8) (Fin 8) ℂ :=
  (8 : ℂ)⁻¹ • X.map (Int.castRingHom ℂ)

lemma cm_mul (X Y : Matrix (Fin 8) (Fin 8) ℤ) :
    cm X * cm Y = ((8 : ℂ)⁻¹ * (8 : ℂ)⁻¹) • (X * Y).map (Int.castRingHom ℂ) := by
  rw [cm, cm, smul_mul_smul_comm, Matrix.map_mul]

lemma cm_add (X Y : Matrix (Fin 8) (Fin 8) ℤ) : cm (X + Y) = cm X + cm Y := by
  rw [cm, cm, cm, Matrix.map_add _ (map_add _), smul_add]

lemma cm_mul_eight {X Y Z : Matrix (Fin 8) (Fin 8) ℤ} (h : X * Y = (8 : ℤ) • Z) :
    cm X * cm Y = cm Z := by
  rw [cm_mul, h, cm]
  ext r c
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, eq_intCast]
  push_cast
  ring

lemma cm_star {X : Matrix (Fin 8) (Fin 8) ℤ} (h : X.transpose = X) : star (cm X) = cm X := by
  ext r c
  have : X c r = X r c := congrFun (congrFun h r) c
  simp [cm, this]

/-- Constant part of `p v a`. -/
noncomputable def A (v : Fin 99) (a : Fin 3) : Matrix (Fin 8) (Fin 8) ℂ := cm (zA (tab v.val a.val))

/-- `eps` part of `p v a`. -/
noncomputable def B (v : Fin 99) (a : Fin 3) : Matrix (Fin 8) (Fin 8) ℂ := cm (zB (tab v.val a.val))

theorem A_star (v a) : star (A v a) = A v a := cm_star (z_symIdem (tab_lt v a)).1

theorem B_star (v a) : star (B v a) = B v a := cm_star (z_symIdem (tab_lt v a)).2.1

theorem A_idem (v a) : A v a * A v a = A v a := cm_mul_eight (z_symIdem (tab_lt v a)).2.2.1

theorem B_idem (v a) : A v a * B v a + B v a * A v a = B v a := by
  have h := (z_symIdem (tab_lt v a)).2.2.2
  unfold A B
  rw [cm_mul, cm_mul, ← smul_add, ← Matrix.map_add _ (map_add _), h, cm]
  ext r c
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, eq_intCast]
  push_cast
  ring

lemma zero_of_bit {i j : Nat} (hi : i < count) (hj : j < count) (h : bit i j = true) :
    cm (zA i) * cm (zA j) = 0 ∧ cm (zA i) * cm (zB j) + cm (zB i) * cm (zA j) = 0 := by
  obtain ⟨h1, h2⟩ := z_zero hi hj h
  refine ⟨by rw [cm_mul, h1]; simp, ?_⟩
  rw [cm_mul, cm_mul, ← smul_add, ← Matrix.map_add _ (map_add _), h2]
  simp

theorem orth (v) {a b : Fin 3} (hab : a ≠ b) :
    A v a * A v b = 0 ∧ A v a * B v b + B v a * A v b = 0 :=
  zero_of_bit (tab_lt v a) (tab_lt v b) (bit_row v hab)

theorem edge {v w : Fin 99} (h : Hmps.graph.Adj v w) (a : Fin 3) :
    A v a * A w a = 0 ∧ A v a * B w a + B v a * A w a = 0 :=
  zero_of_bit (tab_lt v a) (tab_lt w a) (bit_edge h a)

theorem A_sum (v) : ∑ a, A v a = 1 := by
  have h := (z_sum v).1
  rw [Fin.sum_univ_three] at h ⊢
  unfold A
  rw [← cm_add, ← cm_add, h, cm]
  ext r c
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul, eq_intCast]
  split <;> norm_num

theorem B_sum (v) : ∑ a, B v a = 0 := by
  have h := (z_sum v).2
  rw [Fin.sum_univ_three] at h ⊢
  unfold B
  rw [← cm_add, ← cm_add, h, cm]
  ext r c
  simp

/-! ### The model in the dual numbers -/

open TrivSqZeroExt

/-- The quantum colouring `p = A + eps B`. -/
noncomputable def pModel (v : Fin 99) (a : Fin 3) : DualNumber (Matrix (Fin 8) (Fin 8) ℂ) :=
  inl (A v a) + inr (B v a)

@[simp] lemma fst_pModel (v a) : (pModel v a).fst = A v a := by simp [pModel]

@[simp] lemma snd_pModel (v a) : (pModel v a).snd = B v a := by simp [pModel]

theorem pModel_isQuantumColouring : Hmps.IsQuantumColouring Hmps.graph pModel where
  idem v a := by
    ext1
    · simp [A_idem]
    · simp [B_idem]
  orth v a b hab := by
    ext1
    · simp [(orth v hab).1]
    · simp [(orth v hab).2]
  sum_one v := by
    ext1
    · simp [fst_sum, A_sum]
    · simp [snd_sum, B_sum]
  edge v w a h := by
    ext1
    · simp [(edge h a).1]
    · simp [(edge h a).2]

theorem pModel_star (v a) : star (pModel v a) = pModel v a := by
  ext1
  · simp [A_star]
  · simp [B_star]

/-! ### The word does not vanish -/

theorem w_entry :
    (zA (tab 1 1) * zA (tab 83 1) * zB (tab 64 2) + (zA (tab 1 1) * zB (tab 83 1)
      + zB (tab 1 1) * zA (tab 83 1)) * zA (tab 64 2) : Matrix (Fin 8) (Fin 8) ℤ) 0 4 = 256 := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_eight]
  decide +kernel

theorem pModel_word_ne_zero : pModel 1 1 * pModel 83 1 * pModel 64 2 ≠ 0 := by
  intro h
  have h2 : A 1 1 * A 83 1 * B 64 2 + (A 1 1 * B 83 1 + B 1 1 * A 83 1) * A 64 2 = 0 := by
    have := congrArg TrivSqZeroExt.snd h
    rw [add_mul]
    simpa [DualNumber.snd_mul, add_mul] using this
  have h3 := congrFun (congrFun h2 0) 4
  have key : A 1 1 * A 83 1 * B 64 2 + (A 1 1 * B 83 1 + B 1 1 * A 83 1) * A 64 2
      = ((8 : ℂ)⁻¹ * (8 : ℂ)⁻¹ * (8 : ℂ)⁻¹) •
        (zA (tab 1 1) * zA (tab 83 1) * zB (tab 64 2) + (zA (tab 1 1) * zB (tab 83 1)
          + zB (tab 1 1) * zA (tab 83 1)) * zA (tab 64 2)).map (Int.castRingHom ℂ) := by
    simp only [A, B, cm, Matrix.map_add _ (map_add _), Matrix.map_mul, smul_mul_assoc, mul_smul_comm,
      smul_smul, ← smul_add, add_mul, mul_assoc]
    rfl
  rw [key, Matrix.smul_apply, Matrix.map_apply, w_entry] at h3
  norm_num at h3

end Hmps.Model

#print axioms Hmps.Model.pModel_isQuantumColouring
#print axioms Hmps.Model.pModel_star
#print axioms Hmps.Model.pModel_word_ne_zero
