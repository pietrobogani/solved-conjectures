import SA1.Defs
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Ring

namespace SA1

noncomputable def ζ : ℂ := ZMod.stdAddChar (1 : ZMod 1800)

noncomputable def sumF (a : ℕ) : ℂ := ∑ x ∈ (Finset.range 900).filter InF, ζ ^ (2 * x * a)

noncomputable def sumE (a : ℕ) : ℂ := ∑ x ∈ (Finset.range 900).filter InE, ζ ^ (2 * x * a)

theorem isPrimitiveRoot_ζ : IsPrimitiveRoot ζ 1800 := by
  have h : ζ = Complex.exp (2 * Real.pi * Complex.I / ((1800 : ℕ) : ℂ)) := by
    simpa only [ζ, Int.cast_one, mul_one] using
      (ZMod.stdAddChar_coe (N := 1800) (1 : ℤ))
  rw [h]
  exact Complex.isPrimitiveRoot_exp 1800 (by decide)

namespace Layers

private def box : Finset (ℕ × ℕ × ℕ) :=
  Finset.range 2 ×ˢ (Finset.range 3 ×ˢ Finset.range 5)

private def boxIndex (p q r : ℕ) (t : ℕ × ℕ × ℕ) : ℕ :=
  (p * t.1 + q * t.2.1 + r * t.2.2) % 900

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem boxF_eq :
    (Finset.range 900).filter InF = box.image (boxIndex 225 100 2880) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem boxE_eq :
    (Finset.range 900).filter InE = box.image (boxIndex 450 300 576) := by
  decide +kernel

private theorem boxF_inj : Set.InjOn (boxIndex 225 100 2880) ↑box := by
  apply Finset.card_image_iff.mp
  decide +kernel

private theorem boxE_inj : Set.InjOn (boxIndex 450 300 576) ↑box := by
  apply Finset.card_image_iff.mp
  decide +kernel

private theorem pow_mod_box (x a : ℕ) :
    ζ ^ (2 * (x % 900) * a) = ζ ^ (2 * x * a) := by
  have h : 2 * x * a = 2 * (x % 900) * a + 1800 * (x / 900 * a) := by
    calc
      2 * x * a = 2 * (x % 900 + 900 * (x / 900)) * a :=
        congrArg (fun t : ℕ => 2 * t * a) (Nat.mod_add_div x 900).symm
      _ = _ := by ring
  rw [h, pow_add, pow_mul ζ 1800 (x / 900 * a),
    isPrimitiveRoot_ζ.pow_eq_one, one_pow, mul_one]

theorem box_sum (p q r a : ℕ) (hinj : Set.InjOn (boxIndex p q r) ↑box) :
    (∑ x ∈ box.image (boxIndex p q r), ζ ^ (2 * x * a)) =
      (∑ i ∈ Finset.range 2, (ζ ^ (2 * p * a)) ^ i) *
        ((∑ j ∈ Finset.range 3, (ζ ^ (2 * q * a)) ^ j) *
          (∑ k ∈ Finset.range 5, (ζ ^ (2 * r * a)) ^ k)) := by
  rw [Finset.sum_image hinj]
  unfold box
  simp only [Finset.sum_product]
  calc
    _ = ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 3, ∑ k ∈ Finset.range 5,
        (ζ ^ (2 * p * a)) ^ i *
          ((ζ ^ (2 * q * a)) ^ j * (ζ ^ (2 * r * a)) ^ k) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      dsimp [boxIndex]
      rw [pow_mod_box]
      simp only [← pow_mul, ← pow_add]
      apply congrArg (fun n : ℕ => ζ ^ n)
      ring
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]

private theorem geom_zero {x : ℂ} {n : ℕ} (h1 : x ≠ 1) (hn : x ^ n = 1) :
    ∑ i ∈ Finset.range n, x ^ i = 0 := by
  rw [geom_sum_eq h1, hn]
  simp

private theorem geom_ne_zero {x : ℂ} {n : ℕ} (h1 : x ≠ 1) (hn : x ^ n ≠ 1) :
    ∑ i ∈ Finset.range n, x ^ i ≠ 0 := by
  rw [geom_sum_eq h1]
  exact div_ne_zero (sub_ne_zero.2 hn) (sub_ne_zero.2 h1)

private theorem geom_zero_iff {x : ℂ} {n : ℕ} (hn : n ≠ 0) :
    (∑ i ∈ Finset.range n, x ^ i) = 0 ↔ x ^ n = 1 ∧ x ≠ 1 := by
  by_cases hx : x = 1
  · subst x
    simp [hn]
  · refine ⟨?_, fun h => geom_zero hx h.1⟩
    intro hs
    refine ⟨?_, hx⟩
    by_contra hp
    exact geom_ne_zero hx hp hs

private theorem dvd_mul_reduce (c a : ℕ) :
    (1800 ∣ c * a) ↔ (1800 ∣ c * (a % 1800)) := by
  simp only [Nat.dvd_iff_mod_eq_zero]
  conv_lhs => rw [Nat.mul_mod]
  conv_rhs => rw [Nat.mul_mod]
  simp only [Nat.mod_mod]

theorem factor_zero (c a n : ℕ) (hn : n ≠ 0) :
    (∑ i ∈ Finset.range n, (ζ ^ (c * a)) ^ i) = 0 ↔
      (1800 ∣ (c * n) * (a % 1800)) ∧ ¬ (1800 ∣ c * (a % 1800)) := by
  rw [geom_zero_iff hn, ← pow_mul, Ne,
    isPrimitiveRoot_ζ.pow_eq_one_iff_dvd, isPrimitiveRoot_ζ.pow_eq_one_iff_dvd,
    show c * a * n = c * n * a by ac_rfl,
    dvd_mul_reduce (c * n) a, dvd_mul_reduce c a]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem arithmeticF : ∀ t : Fin 1800,
    ((1800 ∣ (450 * 2) * t.val) ∧ ¬ (1800 ∣ 450 * t.val)) ∨
      ((1800 ∣ (200 * 3) * t.val) ∧ ¬ (1800 ∣ 200 * t.val)) ∨
      ((1800 ∣ (5760 * 5) * t.val) ∧ ¬ (1800 ∣ 5760 * t.val)) ↔ ZeroF t.val := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem arithmeticE : ∀ t : Fin 1800,
    ((1800 ∣ (900 * 2) * t.val) ∧ ¬ (1800 ∣ 900 * t.val)) ∨
      ((1800 ∣ (600 * 3) * t.val) ∧ ¬ (1800 ∣ 600 * t.val)) ∨
      ((1800 ∣ (1152 * 5) * t.val) ∧ ¬ (1800 ∣ 1152 * t.val)) ↔ ZeroE t.val := by
  decide +kernel

theorem zeroF_mod (a : ℕ) : ZeroF (a % 1800) ↔ ZeroF a := by
  simp only [ZeroF,
    Nat.mod_mod_of_dvd a (show 4 ∣ 1800 by decide),
    Nat.mod_mod_of_dvd a (show 3 ∣ 1800 by decide),
    Nat.mod_mod_of_dvd a (show 9 ∣ 1800 by decide),
    Nat.mod_mod_of_dvd a (show 5 ∣ 1800 by decide)]

theorem zeroE_mod (a : ℕ) : ZeroE (a % 1800) ↔ ZeroE a := by
  simp only [ZeroE,
    Nat.mod_mod_of_dvd a (show 2 ∣ 1800 by decide),
    Nat.mod_mod_of_dvd a (show 3 ∣ 1800 by decide),
    Nat.mod_mod_of_dvd a (show 5 ∣ 1800 by decide),
    Nat.mod_mod_of_dvd a (show 25 ∣ 1800 by decide)]

end Layers

theorem sumF_eq_zero_iff (a : ℕ) : sumF a = 0 ↔ ZeroF a := by
  unfold sumF
  rw [Layers.boxF_eq, Layers.box_sum 225 100 2880 a Layers.boxF_inj,
    mul_eq_zero, mul_eq_zero,
    Layers.factor_zero 450 a 2 (by decide),
    Layers.factor_zero 200 a 3 (by decide),
    Layers.factor_zero 5760 a 5 (by decide)]
  exact (Layers.arithmeticF ⟨a % 1800, Nat.mod_lt a (by decide)⟩).trans
    (Layers.zeroF_mod a)

theorem sumE_eq_zero_iff (a : ℕ) : sumE a = 0 ↔ ZeroE a := by
  unfold sumE
  rw [Layers.boxE_eq, Layers.box_sum 450 300 576 a Layers.boxE_inj,
    mul_eq_zero, mul_eq_zero,
    Layers.factor_zero 900 a 2 (by decide),
    Layers.factor_zero 600 a 3 (by decide),
    Layers.factor_zero 1152 a 5 (by decide)]
  exact (Layers.arithmeticE ⟨a % 1800, Nat.mod_lt a (by decide)⟩).trans
    (Layers.zeroE_mod a)

end SA1
