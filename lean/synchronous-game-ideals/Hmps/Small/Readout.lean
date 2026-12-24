import Hmps.Small.Game
import Hmps.Criterion
import Hmps.Core

/-!
Readout for the eight-question game: every strategy in a ring without 2-torsion satisfies
`P (1 - b) P = 0` (the readout). The relations of each question are identities of
integer functions on its answers, and `Hmps.core` does the rest.
-/

namespace Hmps.Small

open Hmps.Published (IsStrategy)
open Var

variable {R : Type*} [Ring R] {p : Fin 8 → Fin 8 → R}

/-- An inadmissible answer is never given. -/
theorem p_eq_zero (hp : IsStrategy game p) {q a : Fin 8} (h : admissible q a = false) :
    p q a = 0 := by
  obtain ⟨r, hr⟩ := exists_ne q
  rw [← mul_one (p q a), ← hp.sum_one r, Finset.mul_sum]
  exact Finset.sum_eq_zero fun b _ => hp.zero _ _ _ _ (rule_inadmissible hr.symm h b)

/-- `f ↦ Σ_a f(a) p_{q,a}`. -/
def rowHom (hp : IsStrategy game p) (q : Fin 8) : (Fin 8 → ℤ) →+* R where
  toFun f := ∑ a, f a • p q a
  map_one' := by simp [hp.sum_one]
  map_zero' := by simp
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_mul' f g := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single a]
    · rw [smul_mul_smul_comm, hp.idem, Pi.mul_apply]
    · intro b _ hb
      rw [smul_mul_smul_comm, hp.orth q a b hb.symm, smul_zero]
    · intro h; exact absurd (Finset.mem_univ a) h

/-- Only the values on admissible answers matter. -/
theorem rowHom_congr (hp : IsStrategy game p) (q : Fin 8) {f g : Fin 8 → ℤ}
    (h : ∀ a, admissible q a = true → f a = g a) : rowHom hp q f = rowHom hp q g := by
  show (∑ a, f a • p q a) = ∑ a, g a • p q a
  refine Finset.sum_congr rfl fun a _ => ?_
  show f a • p q a = g a • p q a
  cases ha : admissible q a
  · rw [p_eq_zero hp ha, smul_zero, smul_zero]
  · rw [h a ha]

/-- The indicator of the value `1` of `X` on the answers to question `q`. -/
def ind (q : Fin 8) (X : Var) (a : Fin 8) : ℤ := if val q a X = some true then 1 else 0

/-- The projection of the variable `X` as read in question `q`. -/
def E (hp : IsStrategy game p) (q : Fin 8) (X : Var) : R := rowHom hp q (ind q X)

theorem E_idem (hp : IsStrategy game p) (q : Fin 8) (X : Var) : E hp q X * E hp q X = E hp q X := by
  rw [E, ← map_mul]
  refine rowHom_congr hp q fun a _ => ?_
  rw [Pi.mul_apply, ind]
  split_ifs <;> simp

theorem E_comm (hp : IsStrategy game p) (q : Fin 8) (U V : Var) : Commute (E hp q U) (E hp q V) :=
  (Commute.all (ind q U) (ind q V)).map (rowHom hp q)

/-- A variable has the same projection in all questions that contain it. -/
theorem E_same (hp : IsStrategy game p) (q r : Fin 8) (X : Var) (hq : X ∈ vars q) (hr : X ∈ vars r) :
    E hp q X = E hp r X := by
  rcases eq_or_ne q r with rfl | h
  · rfl
  have h1 : E hp q X = ∑ a, ∑ c, ind q X a • (p q a * p r c) := by
    show (∑ a, ind q X a • p q a) = _
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.smul_sum, ← Finset.mul_sum, hp.sum_one, mul_one]
  have h2 : E hp r X = ∑ a, ∑ c, ind r X c • (p q a * p r c) := by
    show (∑ c, ind r X c • p r c) = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.smul_sum, ← Finset.sum_mul, hp.sum_one, one_mul]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  cases hac : rule q r a c
  · rw [hp.zero q r a c hac, smul_zero, smul_zero]
  · have : val q a X = val r c X := by
      simp only [rule, if_neg h, Bool.and_eq_true, List.all_eq_true] at hac
      simpa [hr] using hac.2 X hq
    rw [ind, ind, this]

theorem le_of (hp : IsStrategy game p) (q : Fin 8) (f g : Fin 8 → ℤ)
    (h : ∀ a, admissible q a = true → f a * (1 - g a) = 0) :
    Hmps.Le (rowHom hp q f) (rowHom hp q g) := by
  have h' : rowHom hp q (f * (1 - g)) = 0 :=
    (rowHom_congr hp q (g := 0) h).trans (map_zero _)
  refine ⟨?_, ?_⟩
  · rwa [← map_one (rowHom hp q), ← map_sub, ← map_mul]
  · rwa [← map_one (rowHom hp q), ← map_sub, ← map_mul, mul_comm]

theorem link_of (hp : IsStrategy game p) (q : Fin 8) (f g c : Fin 8 → ℤ)
    (h : ∀ a, admissible q a = true → f a * g a * (1 - c a) = 0 ∧ f a * (1 - g a) * c a = 0) :
    Hmps.Link (rowHom hp q f) (rowHom hp q g) (rowHom hp q c) := by
  refine ⟨(Commute.all f g).map (rowHom hp q), ?_, ?_⟩
  · rw [← map_mul]
    exact le_of hp q _ _ fun a ha => (h a ha).1
  · rw [← map_one (rowHom hp q), ← map_sub, ← map_mul, ← map_sub]
    refine le_of hp q _ _ fun a ha => ?_
    simpa only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, sub_sub_cancel] using (h a ha).2

theorem xnor_of (hp : IsStrategy game p) (q : Fin 8) (f g c : Fin 8 → ℤ)
    (h : ∀ a, admissible q a = true →
      (f a * g a * (1 - c a) = 0 ∧ f a * (1 - g a) * c a = 0) ∧
      ((1 - f a) * g a * (1 - (1 - c a)) = 0 ∧ (1 - f a) * (1 - g a) * (1 - c a) = 0)) :
    Hmps.Xnor (rowHom hp q f) (rowHom hp q g) (rowHom hp q c) := by
  refine ⟨link_of hp q f g c fun a ha => (h a ha).1, ?_⟩
  rw [← map_one (rowHom hp q), ← map_sub, ← map_sub]
  exact link_of hp q _ _ _ fun a ha => (h a ha).2

/-- **Readout.** `P (1 - b) P = 0` for the projections `P` of question 1 and `b` of question 4. -/
theorem E_readout (h2 : ∀ a : R, a + a = 0 → a = 0) (hp : IsStrategy game p) :
    E hp 0 P * (1 - E hp 3 b) * E hp 0 P = 0 := by
  have same := E_same hp
  refine Hmps.core h2 (X1 := E hp 0 X1) (X2 := E hp 0 X2) (XX := E hp 0 XX) (Z1 := E hp 1 Z1)
    (Z2 := E hp 1 Z2) (ZZ := E hp 1 ZZ) (XZ := E hp 2 XZ) (ZX := E hp 2 ZX) (YY := E hp 2 Y)
    (b := E hp 3 b) (g := E hp 3 b * (1 - E hp 1 Z1)) (x := E hp 4 x) (P := E hp 0 P)
    (d := E hp 6 d) (t := (1 - E hp 1 Z2) * E hp 0 P)
    (E_idem ..) (E_idem ..) (E_idem ..) (E_idem ..) ?hg (E_idem ..)
    ?hXX ?hZZ ?hYY ?hXZ ?hZX ?hsq ?hbX ?hb ?hgZ ?hZg ?hx ?hPX ?hXP ?hd ?ht ?htd ?hxd
  case hg =>
    have c : Commute (E hp 3 b) (1 - E hp 1 Z1) := by
      rw [same 3 4 b (by decide) (by decide), same 1 4 Z1 (by decide) (by decide)]
      exact (Commute.one_right _).sub_right (E_comm ..)
    have i : IsIdempotentElem (1 - E hp 1 Z1) := IsIdempotentElem.one_sub (E_idem ..)
    exact (IsIdempotentElem.mul_of_commute c (E_idem ..) i).eq
  case hXX =>
    exact xnor_of hp 0 (ind 0 X2) (ind 0 X1) (ind 0 XX) (by decide +kernel)
  case hZZ =>
    exact xnor_of hp 1 (ind 1 Z2) (ind 1 ZZ) (ind 1 Z1) (by decide +kernel)
  case hYY =>
    exact xnor_of hp 2 (ind 2 XZ) (ind 2 ZX) (ind 2 Y) (by decide +kernel)
  case hXZ =>
    rw [same 1 3 Z2 (by decide) (by decide), same 0 3 X1 (by decide) (by decide),
      same 2 3 XZ (by decide) (by decide)]
    exact xnor_of hp 3 (ind 3 Z2) (ind 3 X1) (ind 3 XZ) (by decide +kernel)
  case hZX =>
    rw [same 0 4 X2 (by decide) (by decide), same 2 4 ZX (by decide) (by decide),
      same 1 4 Z1 (by decide) (by decide)]
    exact xnor_of hp 4 (ind 4 X2) (ind 4 ZX) (ind 4 Z1) (by decide +kernel)
  case hsq =>
    rw [same 0 5 XX (by decide) (by decide), same 1 5 ZZ (by decide) (by decide),
      same 2 5 Y (by decide) (by decide),
      show 1 - E hp 5 Y = rowHom hp 5 (1 - ind 5 Y) by rw [map_sub, map_one]; rfl]
    exact xnor_of hp 5 (ind 5 XX) (ind 5 ZZ) (1 - ind 5 Y) (by decide +kernel)
  case hbX =>
    rw [same 0 3 X1 (by decide) (by decide)]
    exact (E_comm ..).eq
  case hb =>
    rw [same 1 4 Z1 (by decide) (by decide), same 3 4 b (by decide) (by decide),
      show 1 - E hp 4 Z1 = rowHom hp 4 (1 - ind 4 Z1) by rw [map_sub, map_one]; rfl,
      show E hp 4 b * rowHom hp 4 (1 - ind 4 Z1) = rowHom hp 4 (ind 4 b * (1 - ind 4 Z1)) by
        rw [map_mul]; rfl]
    exact link_of hp 4 (1 - ind 4 Z1) (ind 4 b) _ (by decide +kernel)
  case hgZ =>
    rw [same 1 4 Z1 (by decide) (by decide), same 3 4 b (by decide) (by decide),
      show 1 - E hp 4 Z1 = rowHom hp 4 (1 - ind 4 Z1) by rw [map_sub, map_one]; rfl,
      show E hp 4 b * rowHom hp 4 (1 - ind 4 Z1) = rowHom hp 4 (ind 4 b * (1 - ind 4 Z1)) by
        rw [map_mul]; rfl]
    exact le_of hp 4 _ _ (by decide +kernel)
  case hZg =>
    have cb : Commute (E hp 1 Z2) (E hp 3 b) := by
      rw [same 1 3 Z2 (by decide) (by decide)]; exact E_comm ..
    exact (cb.mul_right ((Commute.one_right _).sub_right (E_comm hp 1 Z2 Z1))).eq
  case hx =>
    rw [same 1 4 Z1 (by decide) (by decide), same 3 4 b (by decide) (by decide),
      same 0 4 X2 (by decide) (by decide),
      show 1 - E hp 4 b * (1 - E hp 4 Z1) = rowHom hp 4 (1 - ind 4 b * (1 - ind 4 Z1)) by
        rw [map_sub, map_mul, map_sub, map_one]; rfl]
    exact xnor_of hp 4 _ (ind 4 X2) (ind 4 x) (by decide +kernel)
  case hPX =>
    exact le_of hp 0 (ind 0 P) (ind 0 X1) (by decide +kernel)
  case hXP => exact (E_comm ..).eq
  case hd =>
    rw [same 1 6 Z2 (by decide) (by decide), same 0 6 P (by decide) (by decide)]
    exact link_of hp 6 (ind 6 Z2) (ind 6 P) (ind 6 d) (by decide +kernel)
  case ht =>
    rw [same 1 6 Z2 (by decide) (by decide), same 0 6 P (by decide) (by decide),
      show 1 - E hp 6 Z2 = rowHom hp 6 (1 - ind 6 Z2) by rw [map_sub, map_one]; rfl,
      show rowHom hp 6 (1 - ind 6 Z2) * E hp 6 P = rowHom hp 6 ((1 - ind 6 Z2) * ind 6 P) by
        rw [map_mul]; rfl]
    exact link_of hp 6 (1 - ind 6 Z2) (ind 6 P) _ (by decide +kernel)
  case htd =>
    rw [same 1 6 Z2 (by decide) (by decide), same 0 6 P (by decide) (by decide),
      show (1 - E hp 6 Z2) * E hp 6 P = rowHom hp 6 ((1 - ind 6 Z2) * ind 6 P) by
        rw [map_mul, map_sub, map_one]; rfl,
      show 1 - E hp 6 d = rowHom hp 6 (1 - ind 6 d) by rw [map_sub, map_one]; rfl]
    exact le_of hp 6 _ _ (by decide +kernel)
  case hxd =>
    rw [same 4 7 x (by decide) (by decide), same 6 7 d (by decide) (by decide)]
    exact (E_comm ..).eq

/-- The sum of the `p_{q,a}` over the answers with a given value of `X`, as a row function. -/
theorem sum_eq_rowHom (hp : IsStrategy game p) (q : Fin 8) (X : Var) (t : Bool) :
    ∑ a with val q a X = some t, p q a =
      rowHom hp q fun a => if val q a X = some t then 1 else 0 := by
  show _ = ∑ a, (if val q a X = some t then (1 : ℤ) else 0) • p q a
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp [*]

/-- **The readout** for strategies: `P c P = 0` with `P` from question 1 and `c = 1 - b` from
question 4. -/
theorem readout (h2 : ∀ a : R, a + a = 0 → a = 0) (hp : IsStrategy game p) :
    (∑ a with val 0 a P = some true, p 0 a) * (∑ a with val 3 a b = some false, p 3 a) *
      (∑ a with val 0 a P = some true, p 0 a) = 0 := by
  have hP : ∑ a with val 0 a P = some true, p 0 a = E hp 0 P := by
    rw [sum_eq_rowHom hp]; rfl
  have hc : ∑ a with val 3 a b = some false, p 3 a = 1 - E hp 3 b := by
    rw [sum_eq_rowHom hp, E, ← map_one (rowHom hp 3), ← map_sub]
    refine rowHom_congr hp 3 ?_
    unfold ind
    decide +kernel
  rw [hP, hc]
  exact E_readout h2 hp

end Hmps.Small
