import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

namespace Hmps

/-- A quantum colouring of `G` with colours `C` in a unital ring. -/
structure IsQuantumColouring {V C A : Type*} [Fintype C] [Ring A] (G : SimpleGraph V)
    (p : V → C → A) : Prop where
  idem : ∀ v a, p v a * p v a = p v a
  orth : ∀ v a b, a ≠ b → p v a * p v b = 0
  sum_one : ∀ v, ∑ a, p v a = 1
  edge : ∀ v w a, G.Adj v w → p v a * p w a = 0

namespace IsQuantumColouring

variable {V R : Type*} [Ring R] {G : SimpleGraph V} {p : V → Fin 3 → R}
variable (hp : IsQuantumColouring G p)
include hp

theorem sum_three (v : V) {c d e : Fin 3} (hcd : c ≠ d) (hde : d ≠ e) (hce : c ≠ e) :
    p v c + p v d + p v e = 1 := by
  rw [← hp.sum_one v, Fin.sum_univ_three]
  fin_cases c <;> fin_cases d <;> fin_cases e <;>
    first
    | exact absurd rfl hcd
    | exact absurd rfl hde
    | exact absurd rfl hce
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> abel)

theorem sum012 (v : V) : p v 0 + p v 1 + p v 2 = 1 :=
  hp.sum_three v (by decide) (by decide) (by decide)

/-- Lemma A: adjacent rows commute. -/
theorem commute_of_adj {v w : V} (h : G.Adj v w) (c d : Fin 3) : Commute (p v c) (p w d) := by
  have hzy : ∀ a, p w a * p v a = 0 := fun a => hp.edge w v a h.symm
  have hyz : ∀ a, p v a * p w a = 0 := fun a => hp.edge v w a h
  by_cases hcd : c = d
  · subst hcd
    rw [commute_iff_eq, hyz, hzy]
  obtain ⟨e, hec, hed⟩ : ∃ e : Fin 3, e ≠ c ∧ e ≠ d := by
    clear hzy hyz; revert c d; decide
  have hz : p w d = 1 - p w c - p w e := by
    rw [← hp.sum_three w (Ne.symm hec) hed hcd]; abel
  have h1 : p v c * p w d * p v d = 0 := by rw [mul_assoc, hzy, mul_zero]
  have h2 : p v c * p w d * p v e = 0 := by
    rw [hz, mul_sub, mul_sub, mul_one, sub_mul, sub_mul, hp.orth v c e (Ne.symm hec), hyz,
      mul_assoc, hzy]
    simp
  have h3 : p v d * p w d * p v c = 0 := by rw [hyz, zero_mul]
  have h4 : p v e * p w d * p v c = 0 := by
    rw [hz, mul_sub, mul_sub, mul_one, sub_mul, sub_mul, hp.orth v e c hec, hyz, mul_assoc, hzy]
    simp
  have hs : p v c + p v d + p v e = 1 := hp.sum_three v hcd (Ne.symm hed) (Ne.symm hec)
  have hl : p v c * p w d = p v c * p w d * p v c := by
    conv_lhs => rw [← mul_one (p v c * p w d), ← hs]
    rw [mul_add, mul_add, h1, h2, add_zero, add_zero]
  have hr : p w d * p v c = p v c * p w d * p v c := by
    conv_lhs => rw [← one_mul (p w d * p v c), ← hs]
    rw [add_mul, add_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, h3, h4, add_zero, add_zero]
  exact hl.trans hr.symm

/-- Lemma B: the three rows of a triangle add to `1` in each colour. -/
theorem triangle_sum {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (c : Fin 3) : p x c + p y c + p z c = 1 := by
  set r : Fin 3 → R := fun c => 1 - p x c - p y c with hr
  have hrr : ∀ c d, c ≠ d → r c * r d = 0 := by
    intro c d hcd
    obtain ⟨e, hec, hed⟩ : ∃ e : Fin 3, e ≠ c ∧ e ≠ d := by
      revert c d; decide
    have hx : p x c + p x d + p x e = 1 := hp.sum_three x hcd (Ne.symm hed) (Ne.symm hec)
    have hy : p y c + p y d + p y e = 1 := hp.sum_three y hcd (Ne.symm hed) (Ne.symm hec)
    have z : ∀ a, p x a * p y a = 0 := fun a => hp.edge x y a hxy
    have hxe : p x e = p x e * p y c + p x e * p y d := by
      conv_lhs => rw [← mul_one (p x e), ← hy]
      rw [mul_add, mul_add, z, add_zero]
    have hye : p y e = p x c * p y e + p x d * p y e := by
      conv_lhs => rw [← one_mul (p y e), ← hx]
      rw [add_mul, add_mul, z, add_zero]
    have htot : p x e + p y e + p x c * p y d + p x d * p y c = 1 := by
      have : (p x c + p x d + p x e) * (p y c + p y d + p y e) = 1 := by rw [hx, hy, one_mul]
      rw [← this]
      simp only [add_mul, mul_add, z, zero_add, add_zero]
      conv_lhs => arg 1; arg 1; arg 1; rw [hxe]
      conv_lhs => arg 1; arg 1; arg 2; rw [hye]
      abel
    have hyx : p y c * p x d = p x d * p y c := (hp.commute_of_adj hxy d c).eq.symm
    have expand : r c * r d = 1 - p x d - p y d - p x c - p y c + p x c * p y d
        + p x d * p y c := by
      simp only [hr, sub_mul, mul_sub, one_mul, mul_one, hp.orth x c d hcd, hp.orth y c d hcd, hyx]
      abel
    have hxe' : p x e = 1 - p x c - p x d := by rw [← hx]; abel
    have hye' : p y e = 1 - p y c - p y d := by rw [← hy]; abel
    rw [expand, ← sub_eq_zero.mpr htot, hxe', hye']
    abel
  have hsum : r 0 + r 1 + r 2 = 1 := by
    have : r 0 + r 1 + r 2 = 1 + 1 + 1 - (p x 0 + p x 1 + p x 2) - (p y 0 + p y 1 + p y 2) := by
      simp only [hr]; abel
    rw [this, hp.sum012, hp.sum012]; abel
  have hzr : ∀ c d, c ≠ d → p z c * r d = 0 := by
    intro c d hcd
    obtain ⟨e, hec, hed⟩ : ∃ e : Fin 3, e ≠ c ∧ e ≠ d := by
      revert c d; decide
    have hx : p x c + p x d + p x e = 1 := hp.sum_three x hcd (Ne.symm hed) (Ne.symm hec)
    have hy : p y c + p y d + p y e = 1 := hp.sum_three y hcd (Ne.symm hed) (Ne.symm hec)
    have zx : p z c * p x c = 0 := hp.edge z x c hxz.symm
    have zy : p z c * p y c = 0 := hp.edge z y c hyz.symm
    have h1 : p z c * p x e = p z c * p x e * p y d := by
      have h0 : p z c * p x e * p y c = 0 := by
        rw [mul_assoc, (hp.commute_of_adj hxy e c).eq, ← mul_assoc, zy, zero_mul]
      conv_lhs => rw [← mul_one (p z c * p x e), ← hy]
      rw [mul_add, mul_add, h0, mul_assoc (p z c) (p x e) (p y e), hp.edge x y e hxy, mul_zero,
        zero_add, add_zero]
    have h2 : p z c * p y d = p z c * p y d * p x e := by
      have h0 : p z c * p y d * p x c = 0 := by
        rw [mul_assoc, ← (hp.commute_of_adj hxy c d).eq, ← mul_assoc, zx, zero_mul]
      have h0' : p z c * p y d * p x d = 0 := by
        rw [mul_assoc, hp.edge y x d hxy.symm, mul_zero]
      conv_lhs => rw [← mul_one (p z c * p y d), ← hx]
      rw [mul_add, mul_add, h0, h0', zero_add, zero_add]
    have h3 : p z c * p x e = p z c * p y d := by
      rw [h1, h2, mul_assoc, mul_assoc, (hp.commute_of_adj hxy e d).eq]
    have hxd : p x d = 1 - p x c - p x e := by rw [← hx]; abel
    simp only [hr]
    rw [mul_sub, mul_sub, mul_one, hxd, mul_sub, mul_sub, mul_one, zx, ← h3]
    abel
  have key : r c = p z c := by
    obtain ⟨d, e, hcd, hde, hce⟩ : ∃ d e : Fin 3, c ≠ d ∧ d ≠ e ∧ c ≠ e := by
      clear hrr hsum hzr hr; revert c; decide
    have hr1 : r c + r d + r e = 1 := by
      rw [← hsum]
      clear hrr hzr hr hsum
      fin_cases c <;> fin_cases d <;> fin_cases e <;>
        first
        | exact absurd rfl hcd
        | exact absurd rfl hde
        | exact absurd rfl hce
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> abel)
    have a : p z c = p z c * r c := by
      conv_lhs => rw [← mul_one (p z c), ← hr1]
      rw [mul_add, mul_add, hzr c d hcd, hzr c e hce, add_zero, add_zero]
    have b : r c = p z c * r c := by
      conv_lhs => rw [← one_mul (r c), ← hp.sum_three z hcd hde hce]
      rw [add_mul, add_mul, hzr d c (Ne.symm hcd), hzr e c (Ne.symm hce), add_zero, add_zero]
    rw [b, ← a]
  have : p z c = 1 - p x c - p y c := key.symm
  rw [this]; abel

end IsQuantumColouring

/-- A triangle of vertices. -/
structure Triangle {V : Type*} (G : SimpleGraph V) (t : Fin 3 → V) : Prop where
  a01 : G.Adj (t 0) (t 1)
  a02 : G.Adj (t 0) (t 2)
  a12 : G.Adj (t 1) (t 2)

/-- A prism: two triangles `t`, `s` with `t i` adjacent to `s i`. -/
structure Prism {V : Type*} (G : SimpleGraph V) (t s : Fin 3 → V) : Prop where
  T : Triangle G t
  S : Triangle G s
  e0 : G.Adj (t 0) (s 0)
  e1 : G.Adj (t 1) (s 1)
  e2 : G.Adj (t 2) (s 2)

theorem Triangle.adj {V : Type*} {G : SimpleGraph V} {t : Fin 3 → V} (h : Triangle G t)
    {i j : Fin 3} (hij : i ≠ j) : G.Adj (t i) (t j) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact h.a01
    | exact h.a02
    | exact h.a12
    | exact h.a01.symm
    | exact h.a02.symm
    | exact h.a12.symm

theorem Prism.adj {V : Type*} {G : SimpleGraph V} {t s : Fin 3 → V} (h : Prism G t s)
    (i : Fin 3) : G.Adj (t i) (s i) := by
  fin_cases i
  exacts [h.e0, h.e1, h.e2]

namespace IsQuantumColouring

variable {V R : Type*} [Ring R] {G : SimpleGraph V} {p : V → Fin 3 → R}
variable (hp : IsQuantumColouring G p)
include hp

theorem triangle_row {t : Fin 3 → V} (h : Triangle G t) (c : Fin 3) :
    p (t 0) c + p (t 1) c + p (t 2) c = 1 :=
  hp.triangle_sum h.a01 h.a02 h.a12 c

theorem triangle_row' {t : Fin 3 → V} (h : Triangle G t) (c : Fin 3) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : p (t i) c + p (t j) c + p (t k) c = 1 :=
  hp.triangle_sum (h.adj hij) (h.adj hik) (h.adj hjk) c

theorem triangle_commute {t : Fin 3 → V} (h : Triangle G t) (i j c d : Fin 3) :
    Commute (p (t i) c) (p (t j) d) := by
  by_cases hij : i = j
  · subst hij
    by_cases hcd : c = d
    · subst hcd; rfl
    rw [commute_iff_eq, hp.orth _ _ _ hcd, hp.orth _ _ _ (Ne.symm hcd)]
  · exact hp.commute_of_adj (h.adj hij) c d

/-- Lemma C, equal colours. -/
theorem prism_same {t s : Fin 3 → V} (h : Prism G t s) {i j : Fin 3} (hij : i ≠ j) (c : Fin 3) :
    Commute (p (s i) c) (p (t j) c) := by
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    revert i j; decide
  have hik := Ne.symm hki
  have hjk := Ne.symm hkj
  have ts : ∀ l a, p (t l) a * p (s l) a = 0 := fun l a => hp.edge _ _ a (h.adj l)
  have st : ∀ l a, p (s l) a * p (t l) a = 0 := fun l a => hp.edge _ _ a (h.adj l).symm
  have htj : p (t j) c = 1 - p (t i) c - p (t k) c := by
    rw [← hp.triangle_row' h.T c hij hjk hik]; abel
  have hs1 : p (s i) c + p (s j) c + p (s k) c = 1 := hp.triangle_row' h.S c hij hjk hik
  have h1 : p (s i) c * p (t j) c * p (s k) c = 0 := by
    rw [htj, mul_sub, mul_sub, mul_one, sub_mul, sub_mul,
      hp.edge (s i) (s k) c (h.S.adj hik), st, mul_assoc, ts]
    simp
  have h2 : p (s i) c * p (t j) c * p (s j) c = 0 := by rw [mul_assoc, ts, mul_zero]
  have h3 : p (s j) c * p (t j) c * p (s i) c = 0 := by rw [st, zero_mul]
  have h4 : p (s k) c * p (t j) c * p (s i) c = 0 := by
    rw [htj, mul_sub, mul_sub, mul_one, sub_mul, sub_mul,
      hp.edge (s k) (s i) c (h.S.adj hki), st, mul_assoc (p (s k) c), ts]
    simp
  have hl : p (s i) c * p (t j) c = p (s i) c * p (t j) c * p (s i) c := by
    conv_lhs => rw [← mul_one (p (s i) c * p (t j) c), ← hs1]
    rw [mul_add, mul_add, h1, h2, add_zero, add_zero]
  have hr : p (t j) c * p (s i) c = p (s i) c * p (t j) c * p (s i) c := by
    conv_lhs => rw [← one_mul (p (t j) c * p (s i) c), ← hs1]
    rw [add_mul, add_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, h3, h4, add_zero, add_zero]
  exact hl.trans hr.symm

/-- Lemma C: all entries of the two triangles of a prism commute. -/
theorem prism_commute {t s : Fin 3 → V} (h : Prism G t s) (i j c d : Fin 3) :
    Commute (p (s i) c) (p (t j) d) := by
  by_cases hij : i = j
  · subst hij; exact hp.commute_of_adj (h.adj i).symm c d
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    revert i j; decide
  have hik := Ne.symm hki
  have hjk := Ne.symm hkj
  have ts : ∀ l a, p (t l) a * p (s l) a = 0 := fun l a => hp.edge _ _ a (h.adj l)
  have st : ∀ l a, p (s l) a * p (t l) a = 0 := fun l a => hp.edge _ _ a (h.adj l).symm
  by_cases hcd : c = d
  · subst hcd; exact hp.prism_same h hij c
  obtain ⟨e, hec, hed⟩ : ∃ e : Fin 3, e ≠ c ∧ e ≠ d := by
    revert c d; decide
  have hdc := Ne.symm hcd
  have hce := Ne.symm hec
  have hde := Ne.symm hed
  have key : ∀ k' i' : Fin 3, i' ≠ j → k' ≠ j → k' ≠ i' → ∀ x y : Fin 3, x ≠ d → y ≠ d → x ≠ y →
      p (t j) d * p (t k') x = p (t k') x * p (t i') y := by
    intro k' i' hi hk hki' x y hx hy hxy
    have tjd : p (t j) d * p (t k') x = p (t j) d * p (t k') x * p (t i') y := by
      conv_lhs => rw [← mul_one (p (t j) d * p (t k') x),
        ← hp.sum_three (t i') hxy hy hx]
      have z1 : p (t j) d * p (t k') x * p (t i') x = 0 := by
        rw [mul_assoc, hp.edge _ _ x (h.T.adj hki'), mul_zero]
      have z2 : p (t j) d * p (t k') x * p (t i') d = 0 := by
        rw [mul_assoc, (hp.triangle_commute h.T k' i' x d).eq, ← mul_assoc,
          hp.edge _ _ d (h.T.adj (Ne.symm hi)), zero_mul]
      rw [mul_add, mul_add, z1, z2, zero_add, add_zero]
    have other : p (t k') x * p (t i') y = p (t j) d * (p (t k') x * p (t i') y) := by
      conv_lhs => rw [← one_mul (p (t k') x * p (t i') y),
        ← hp.sum_three (t j) (Ne.symm hx) hxy (Ne.symm hy)]
      have z1 : p (t j) x * (p (t k') x * p (t i') y) = 0 := by
        rw [← mul_assoc, hp.edge _ _ x (h.T.adj (Ne.symm hk)), zero_mul]
      have z2 : p (t j) y * (p (t k') x * p (t i') y) = 0 := by
        rw [(hp.triangle_commute h.T k' i' x y).eq, ← mul_assoc,
          hp.edge _ _ y (h.T.adj (Ne.symm hi)), zero_mul]
      rw [add_mul, add_mul, z1, z2, add_zero, add_zero]
    rw [tjd, mul_assoc, ← other]
  have htjd : p (t j) d = p (t k) c * p (t i) e + p (t k) e * p (t i) c := by
    have a : p (t j) d = p (t j) d * p (t k) c + p (t j) d * p (t k) e := by
      conv_lhs => rw [← mul_one (p (t j) d), ← hp.sum_three (t k) hcd hde hce]
      rw [mul_add, mul_add, hp.edge _ _ d (h.T.adj (Ne.symm hkj)), add_zero]
    rw [a, key k i hij hkj hki c e hcd hed hce, key k i hij hkj hki e c hed hcd hec]
  have c1 : Commute (p (s i) c) (p (t k) c) := hp.prism_same h hik c
  have c2 : Commute (p (s i) c) (p (t i) e) := hp.commute_of_adj (h.adj i).symm c e
  have z1 : p (s i) c * (p (t k) e * p (t i) c) = 0 := by
    rw [(hp.triangle_commute h.T k i e c).eq, ← mul_assoc, st, zero_mul]
  have z2 : p (t k) e * p (t i) c * p (s i) c = 0 := by rw [mul_assoc, ts, mul_zero]
  rw [commute_iff_eq, htjd, mul_add, add_mul, z1, z2, add_zero, add_zero]
  exact (c1.mul_right c2).eq

end IsQuantumColouring

end Hmps
