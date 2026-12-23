import QI1.Statement
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! # Trigonometric dictionary on `ZMod d` (support for the Fourier module)

`tc n = cos (2π n.val / d)` and `ts n = sin (2π n.val / d)`, as the real and imaginary parts of the
standard additive character, with orthogonality of the discrete cosines and sines. -/

open Finset

noncomputable section

namespace QI1

variable {d : ℕ} [NeZero d]

/-- `cos (2π n.val / d)`. -/
def tc (n : ZMod d) : ℝ := (ZMod.stdAddChar n).re

/-- `sin (2π n.val / d)`. -/
def ts (n : ZMod d) : ℝ := (ZMod.stdAddChar n).im

lemma stdAddChar_mul_eq (k j : ZMod d) :
    ZMod.stdAddChar (k * j) = Complex.exp (↑(angle k j) * Complex.I) := by
  have h : k * j = ((k.val * j.val : ℕ) : ZMod d) := by push_cast; simp
  rw [h, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  unfold angle
  congr 1
  push_cast
  ring

lemma cos_angle (k j : ZMod d) : Real.cos (angle k j) = tc (k * j) := by
  rw [tc, stdAddChar_mul_eq, Complex.exp_ofReal_mul_I_re]

lemma sin_angle (k j : ZMod d) : Real.sin (angle k j) = ts (k * j) := by
  rw [ts, stdAddChar_mul_eq, Complex.exp_ofReal_mul_I_im]

lemma tc_zero : tc (0 : ZMod d) = 1 := by simp [tc]

lemma ts_zero : ts (0 : ZMod d) = 0 := by simp [ts]

lemma tc_add (a b : ZMod d) : tc (a + b) = tc a * tc b - ts a * ts b := by
  simp [tc, ts, AddChar.map_add_eq_mul, Complex.mul_re]

lemma ts_add (a b : ZMod d) : ts (a + b) = ts a * tc b + tc a * ts b := by
  simp [tc, ts, AddChar.map_add_eq_mul, Complex.mul_im]; ring

lemma stdAddChar_neg (n : ZMod d) :
    ZMod.stdAddChar (-n) = (starRingEnd ℂ) (ZMod.stdAddChar n) := by
  rw [ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]; rfl

lemma tc_neg (n : ZMod d) : tc (-n) = tc n := by simp [tc, stdAddChar_neg]

lemma ts_neg (n : ZMod d) : ts (-n) = - ts n := by simp [ts, stdAddChar_neg]

lemma tc_sub (a b : ZMod d) : tc (a - b) = tc a * tc b + ts a * ts b := by
  rw [sub_eq_add_neg, tc_add, tc_neg, ts_neg]; ring

lemma tc_mul_tc (a b : ZMod d) : tc a * tc b = (tc (a - b) + tc (a + b)) / 2 := by
  rw [tc_sub, tc_add]; ring

lemma ts_mul_ts (a b : ZMod d) : ts a * ts b = (tc (a - b) - tc (a + b)) / 2 := by
  rw [tc_sub, tc_add]; ring

lemma sum_stdAddChar (m : ZMod d) :
    ∑ x : ZMod d, ZMod.stdAddChar (m * x) = if m = 0 then (d : ℂ) else 0 := by
  have := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod d) ℂ)) m
    (ZMod.isPrimitive_stdAddChar d)
  simpa [mul_comm, ZMod.card] using this

lemma sum_tc (m : ZMod d) : ∑ x : ZMod d, tc (m * x) = if m = 0 then (d : ℝ) else 0 := by
  have h := congrArg Complex.re (sum_stdAddChar m)
  rw [Complex.re_sum] at h
  simpa [tc, apply_ite Complex.re] using h

lemma sum_ts (m : ZMod d) : ∑ x : ZMod d, ts (m * x) = 0 := by
  have h := congrArg Complex.im (sum_stdAddChar m)
  rw [Complex.im_sum] at h
  simpa [ts, apply_ite Complex.im] using h

lemma sum_tc_tc (a b : ZMod d) :
    ∑ x : ZMod d, tc (a * x) * tc (b * x) =
      d / 2 * ((if a = b then 1 else 0) + (if a = -b then 1 else 0)) := by
  have h : ∀ x : ZMod d, tc (a * x) * tc (b * x) =
      (tc ((a - b) * x) + tc ((a + b) * x)) / 2 := by
    intro x; rw [tc_mul_tc, ← sub_mul, ← add_mul]
  simp_rw [h, ← Finset.sum_div, Finset.sum_add_distrib, sum_tc, sub_eq_zero,
    add_eq_zero_iff_eq_neg]
  split_ifs <;> ring

lemma sum_ts_ts (a b : ZMod d) :
    ∑ x : ZMod d, ts (a * x) * ts (b * x) =
      d / 2 * ((if a = b then 1 else 0) - (if a = -b then 1 else 0)) := by
  have h : ∀ x : ZMod d, ts (a * x) * ts (b * x) =
      (tc ((a - b) * x) - tc ((a + b) * x)) / 2 := by
    intro x; rw [ts_mul_ts, ← sub_mul, ← add_mul]
  simp_rw [h, ← Finset.sum_div, Finset.sum_sub_distrib, sum_tc, sub_eq_zero,
    add_eq_zero_iff_eq_neg]
  split_ifs <;> ring

lemma sum_tc_ts (a b : ZMod d) : ∑ x : ZMod d, tc (a * x) * ts (b * x) = 0 := by
  have h := Fintype.sum_equiv (Equiv.neg (ZMod d)) (fun x => tc (a * (-x)) * ts (b * (-x)))
    (fun x => tc (a * x) * ts (b * x)) (fun x => rfl)
  have h2 : ∀ x : ZMod d, tc (a * (-x)) * ts (b * (-x)) = -(tc (a * x) * ts (b * x)) := by
    intro x; rw [mul_neg, mul_neg, tc_neg, ts_neg]; ring
  simp only [h2, Finset.sum_neg_distrib] at h
  linarith

/-- An odd function sums to zero. -/
lemma sum_odd {f : ZMod d → ℝ} (hf : ∀ x, f (-x) = - f x) : ∑ x, f x = 0 := by
  have h := Fintype.sum_equiv (Equiv.neg (ZMod d)) (fun x => f (-x)) f (fun x => rfl)
  simp only [hf, Finset.sum_neg_distrib] at h
  linarith

end QI1
