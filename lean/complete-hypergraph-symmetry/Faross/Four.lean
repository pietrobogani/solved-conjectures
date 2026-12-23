import Faross.Defs
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Tactic

open scoped ComplexOrder

set_option autoImplicit false

/-! For at least four points there is a magic unitary with non-commuting entries,
built from two non-commuting projections in `M₂(ℂ)`. -/

namespace Faross

private theorem magic_of_two_projections
    {V A : Type*} [Fintype V] [CStarAlgebra A] {n : ℕ}
    (e : V ≃ Fin 2 ⊕ (Fin 2 ⊕ Fin n)) (p r : A)
    (hp : p * p = p) (hps : star p = p)
    (hr : r * r = r) (hrs : star r = r)
    (hn : ¬ Commute p r) :
    ∃ q : Matrix V V A,
      IsMagicUnitary q ∧ ∃ i j k l, ¬ Commute (q i j) (q k l) := by
  classical
  let M : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Fin n)) (Fin 2 ⊕ (Fin 2 ⊕ Fin n)) A := fun i j =>
    match i, j with
    | .inl a, .inl b => if a = b then p else 1 - p
    | .inr (.inl a), .inr (.inl b) => if a = b then r else 1 - r
    | .inr (.inr a), .inr (.inr b) => if a = b then 1 else 0
    | _, _ => 0
  have compl_idem (a : A) (ha : a * a = a) :
      (1 - a) * (1 - a) = 1 - a := by
    rw [sub_mul, one_mul, mul_sub, mul_one, ha, sub_self, sub_zero]
  have compl_star (a : A) (ha : star a = a) :
      star (1 - a) = 1 - a := by
    rw [star_sub, star_one, ha]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have row₂ (a : A) (i : Fin 2) :
      (∑ j : Fin 2, if i = j then a else 1 - a) = 1 := by
    have hi : i = 0 ∨ i = 1 := by
      fin_cases i <;> decide
    rcases hi with rfl | rfl <;>
      simp [Fin.sum_univ_two, h01, Ne.symm h01]
  have rowId (i : Fin n) :
      (∑ j : Fin n, if i = j then (1 : A) else 0) = 1 := by
    calc
      _ = (if i = i then (1 : A) else 0) := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          simp [Ne.symm hji]
        · simp
      _ = 1 := by simp
  have hrow (i : (Fin 2 ⊕ (Fin 2 ⊕ Fin n))) : (∑ j : (Fin 2 ⊕ (Fin 2 ⊕ Fin n)), M i j) = 1 := by
    rcases i with i | (i | i) <;>
      simp [M, Fintype.sum_sum_type, row₂, rowId]
  have hsym (i j : (Fin 2 ⊕ (Fin 2 ⊕ Fin n))) : M i j = M j i := by
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [M, eq_comm]
  refine ⟨fun i j => M (e i) (e j), ?_⟩
  constructor
  · constructor
    · have hM (i j : (Fin 2 ⊕ (Fin 2 ⊕ Fin n))) : M i j * M i j = M i j := by
        rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
          simp only [M] <;> (try split_ifs) <;>
          simp [hp, hr, compl_idem p hp, compl_idem r hr]
      exact fun i j => hM (e i) (e j)
    · have hM (i j : (Fin 2 ⊕ (Fin 2 ⊕ Fin n))) : star (M i j) = M i j := by
        rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
          simp only [M] <;> (try split_ifs) <;>
          simp [hps, hrs, compl_star p hps, compl_star r hrs]
      exact fun i j => hM (e i) (e j)
    · intro i
      exact (e.sum_comp (fun j => M (e i) j)).trans (hrow (e i))
    · intro j
      calc
        _ = ∑ i : V, M (e j) (e i) :=
          Finset.sum_congr rfl (fun i _ => hsym (e i) (e j))
        _ = 1 := (e.sum_comp (fun i => M (e j) i)).trans (hrow (e j))
  · let i : V := e.symm (.inl 0)
    let k : V := e.symm (.inr (.inl 0))
    refine ⟨i, i, k, k, ?_⟩
    change ¬ Commute (M (e i) (e i)) (M (e k) (e k))
    simpa [i, k, M] using hn

theorem exists_magic_not_commute.{u} (V : Type u) [Fintype V] (h : 4 ≤ Fintype.card V) :
    ∃ (B : Type u) (_ : CStarAlgebra B) (q : Matrix V V B),
      IsMagicUnitary q ∧ ∃ i j k l, ¬ Commute (q i j) (q k l) := by
  classical
  let I : Type u := ULift.{u} (Fin 2)
  let t : Fin 2 ≃ I := Equiv.ulift.symm
  let B : Type u := CStarMatrix I I ℂ
  let : CStarAlgebra B :=
    inferInstanceAs (CStarAlgebra (CStarMatrix I I ℂ))
  let P : Matrix I I ℂ := fun i j => if i = t 0 ∧ j = t 0 then 1 else 0
  let Q : Matrix I I ℂ := fun _ _ => 1 / 2
  have h10 : t 1 ≠ t 0 := by
    intro ht
    exact (by decide : (1 : Fin 2) ≠ 0) (t.injective ht)
  have hmul (a b : Matrix I I ℂ) (i j : I) :
      (a * b) i j = a i (t 0) * b (t 0) j + a i (t 1) * b (t 1) j := by
    rw [Matrix.mul_apply, ← t.sum_comp (fun k : I => a i k * b k j),
      Fin.sum_univ_two]
  have hPm : P * P = P := by
    apply Matrix.ext
    intro i j
    rw [hmul]
    by_cases hi : i = t 0 <;> by_cases hj : j = t 0 <;>
      simp [P, hi, hj, h10]
  have hPs : star P = P := by
    apply Matrix.ext
    intro i j
    change star (P j i) = P i j
    by_cases hi : i = t 0 <;> by_cases hj : j = t 0 <;>
      simp [P, hi, hj]
  have hQm : Q * Q = Q := by
    apply Matrix.ext
    intro i j
    rw [hmul]
    norm_num [Q]
  have hQs : star Q = Q := by
    apply Matrix.ext
    intro i j
    change (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ)
    simp [map_ofNat]
  have hne : P * Q ≠ Q * P := by
    intro he
    have hh := congrArg (fun a : Matrix I I ℂ => a (t 0) (t 1)) he
    rw [hmul, hmul] at hh
    norm_num [P, Q, h10] at hh
  let f : Matrix I I ℂ ≃⋆ₐ[ℂ] B := CStarMatrix.ofMatrixStarAlgEquiv
  let p : B := f P
  let r : B := f Q
  have hp : p * p = p := by
    change f P * f P = f P
    rw [← map_mul, hPm]
  have hps : star p = p := by
    change star (f P) = f P
    rw [← map_star, hPs]
  have hr : r * r = r := by
    change f Q * f Q = f Q
    rw [← map_mul, hQm]
  have hrs : star r = r := by
    change star (f Q) = f Q
    rw [← map_star, hQs]
  have hn : ¬ Commute p r := by
    intro hc
    change f P * f Q = f Q * f P at hc
    apply hne
    apply f.injective
    exact (map_mul f P Q).trans (hc.trans (map_mul f Q P).symm)
  let e : V ≃ Fin 2 ⊕ (Fin 2 ⊕ Fin (Fintype.card V - 4)) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega)
  refine ⟨B, inferInstance, ?_⟩
  exact magic_of_two_projections e p r hp hps hr hrs hn

end Faross
