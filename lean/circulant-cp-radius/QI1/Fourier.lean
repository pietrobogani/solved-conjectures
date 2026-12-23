import QI1.Formula
import QI1.Trig
import Mathlib.Analysis.Convex.Hull

/-! # Fourier dictionary (F1-F8) -/

open Finset

noncomputable section
open scoped Classical

namespace QI1

variable {d : ℕ} [NeZero d]

/-- `|û_k|²` in real form: `(∑ u cos)² + (∑ u sin)²` (F4). -/
def dftPow (u : ZMod d → ℝ) (k : ZMod d) : ℝ :=
  (∑ j, u j * Real.cos (angle k j)) ^ 2 + (∑ j, u j * Real.sin (angle k j)) ^ 2

/-- The masses `x(u)_i = (|û_i|² + |û_{-i}|²) / ∑_k |û_k|²`, a single term when `2 i = d`
(F4). -/
def xOf (d : ℕ) [NeZero d] (u : ZMod d → ℝ) (i : ℕ) : ℝ :=
  (if 2 * i = d then dftPow u (i : ZMod d) else dftPow u (i : ZMod d) + dftPow u (-(i : ZMod d))) /
    ∑ k, dftPow u k

/-! ### Orbit representatives in `ZMod d` -/

lemma orbit_bounds {i : ℕ} (hi : i ∈ orbits d) : 1 ≤ i ∧ 2 * i ≤ d := by
  simp only [orbits, Finset.mem_Icc] at hi; omega

lemma orbit_ne_zero {i : ℕ} (hi : i ∈ orbits d) : (i : ZMod d) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have := orbit_bounds hi
  have := Nat.le_of_dvd (by omega) h
  omega

lemma orbit_cast_eq {i i' : ℕ} (hi : i ∈ orbits d) (hi' : i' ∈ orbits d) :
    (i : ZMod d) = (i' : ZMod d) ↔ i = i' := by
  rw [ZMod.natCast_eq_natCast_iff']
  have := orbit_bounds hi
  have := orbit_bounds hi'
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

lemma orbit_cast_eq_neg {i i' : ℕ} (hi : i ∈ orbits d) (hi' : i' ∈ orbits d) :
    (i : ZMod d) = -(i' : ZMod d) ↔ i = i' ∧ 2 * i = d := by
  have hb := orbit_bounds hi
  have hb' := orbit_bounds hi'
  constructor
  · intro h
    have h2 : ((i + i' : ℕ) : ZMod d) = 0 := by push_cast; rw [h]; ring
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd (by omega) h2
    omega
  · rintro ⟨rfl, h⟩
    have h2 : ((i + i : ℕ) : ZMod d) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact ⟨1, by omega⟩
    push_cast at h2
    exact eq_neg_of_add_eq_zero_left h2

/-! ### The inner factors `φ_i(j) = α_i cos + β_i sin` -/

/-- `φ_i(j) = α_i cos(2π i j / d) + β_i sin(2π i j / d)` in the `tc`/`ts` dictionary. -/
def phi (z : ℕ → ℝ × ℝ) (i : ℕ) (j : ZMod d) : ℝ :=
  (z i).1 * tc ((i : ZMod d) * j) + (z i).2 * ts ((i : ZMod d) * j)

lemma sample_eq (S : Finset ℕ) (z : ℕ → ℝ × ℝ) (j : ZMod d) :
    sample d S z j = 1 + ∑ i ∈ S, phi z i j := by
  simp [sample, phi, cos_angle, sin_angle]

lemma sum_ts_tc (a b : ZMod d) : ∑ x : ZMod d, ts (a * x) * tc (b * x) = 0 := by
  rw [← sum_tc_ts b a]; exact Finset.sum_congr rfl fun x _ => mul_comm _ _

lemma sum_phi {z : ℕ → ℝ × ℝ} {i : ℕ} (hi : i ∈ orbits d) : ∑ j : ZMod d, phi z i j = 0 := by
  simp [phi, Finset.sum_add_distrib, ← Finset.mul_sum, sum_tc, sum_ts, orbit_ne_zero hi]

lemma phi_orth {z : ℕ → ℝ × ℝ} {i i' : ℕ} (hi : i ∈ orbits d) (hi' : i' ∈ orbits d)
    (hne : i ≠ i') : ∑ j : ZMod d, phi z i j * phi z i' j = 0 := by
  have h : ∀ j : ZMod d, phi z i j * phi z i' j =
      (z i).1 * (z i').1 * (tc ((i : ZMod d) * j) * tc ((i' : ZMod d) * j)) +
      (z i).1 * (z i').2 * (tc ((i : ZMod d) * j) * ts ((i' : ZMod d) * j)) +
      (z i).2 * (z i').1 * (ts ((i : ZMod d) * j) * tc ((i' : ZMod d) * j)) +
      (z i).2 * (z i').2 * (ts ((i : ZMod d) * j) * ts ((i' : ZMod d) * j)) := by
    intro j; unfold phi; ring
  have e1 : ¬ (i : ZMod d) = (i' : ZMod d) := fun h => hne ((orbit_cast_eq hi hi').mp h)
  have e2 : ¬ (i : ZMod d) = -(i' : ZMod d) := fun h => hne ((orbit_cast_eq_neg hi hi').mp h).1
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, sum_tc_tc, sum_tc_ts, sum_ts_tc,
    sum_ts_ts, if_neg e1, if_neg e2]
  ring

lemma phi_sq {z : ℕ → ℝ × ℝ} {i : ℕ} (hi : i ∈ orbits d) (hb : 2 * i = d → (z i).2 = 0) :
    ∑ j : ZMod d, phi z i j * phi z i j = d * power d z i := by
  have h : ∀ j : ZMod d, phi z i j * phi z i j =
      (z i).1 ^ 2 * (tc ((i : ZMod d) * j) * tc ((i : ZMod d) * j)) +
      2 * (z i).1 * (z i).2 * (tc ((i : ZMod d) * j) * ts ((i : ZMod d) * j)) +
      (z i).2 ^ 2 * (ts ((i : ZMod d) * j) * ts ((i : ZMod d) * j)) := by
    intro j; unfold phi; ring
  have hneg : ((i : ZMod d) = -(i : ZMod d)) ↔ 2 * i = d := by
    rw [orbit_cast_eq_neg hi hi]; simp
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, sum_tc_tc, sum_tc_ts, sum_ts_ts, hneg]
  unfold power mult
  by_cases h2 : 2 * i = d
  · simp [h2, hb h2]; ring
  · simp [h2]; ring

/-- F6a: `∑_j u_z(j) = d` for `z ∈ V_S`. -/
theorem F6_sum {S : Finset ℕ} (hS : S ⊆ orbits d) {z : ℕ → ℝ × ℝ} (hz : z ∈ CoefSpace d S) :
    ∑ j, sample d S z j = d := by
  simp_rw [sample_eq]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  rw [Finset.sum_eq_zero (fun i hi => sum_phi (hS hi))]
  simp

/-- F6b: `∑_j u_z(j)² = d (1 + ∑ e(z))` for `z ∈ V_S`. -/
theorem F6_sq {S : Finset ℕ} (hS : S ⊆ orbits d) {z : ℕ → ℝ × ℝ} (hz : z ∈ CoefSpace d S) :
    ∑ j, sample d S z j ^ 2 = d * (1 + ∑ i ∈ S, evec d S z i) := by
  have hsq : ∀ j : ZMod d, sample d S z j ^ 2 =
      1 + 2 * ∑ i ∈ S, phi z i j + ∑ i ∈ S, ∑ i' ∈ S, phi z i j * phi z i' j := by
    intro j
    rw [sample_eq, ← Finset.sum_mul_sum]; ring
  have key : ∑ j : ZMod d, ∑ i ∈ S, ∑ i' ∈ S, phi z i j * phi z i' j =
      ∑ i ∈ S, (d : ℝ) * evec d S z i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · rw [phi_sq (hS hi) (hz.2 i hi)]; simp [evec, hi]
    · intro i' hi' hne; exact phi_orth (hS hi) (hS hi') (Ne.symm hne)
    · intro h; exact absurd hi h
  have h0 : ∑ j : ZMod d, ∑ i ∈ S, phi z i j = 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero (fun i hi => sum_phi (hS hi))
  rw [Finset.sum_congr rfl (fun j _ => hsq j), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, h0, key, ← Finset.mul_sum]
  simp; ring

/-! ### The vector `a(x)` and orbit sums -/

lemma dpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)

lemma aOf_eq (x : ℕ → ℝ) (l : ZMod d) :
    aOf d x l = 1 - tot d x + ∑ i ∈ orbits d, x i * tc ((i : ZMod d) * l) := by
  simp [aOf, cos_angle]

lemma aOf_neg (x : ℕ → ℝ) (l : ZMod d) : aOf d x (-l) = aOf d x l := by
  simp [aOf_eq, mul_neg, tc_neg]

lemma neg_one_le_tc (n : ZMod d) : -1 ≤ tc n := by
  have := Real.neg_one_le_cos (angle n 1)
  rwa [cos_angle, mul_one] at this

lemma cosSum_aOf (x : ℕ → ℝ) (k : ZMod d) :
    ∑ l, aOf d x l * tc (k * l) = (1 - tot d x) * ∑ l, tc (k * l) +
      ∑ i ∈ orbits d, x i * ∑ l : ZMod d, tc ((i : ZMod d) * l) * tc (k * l) := by
  have h : ∀ l : ZMod d, aOf d x l * tc (k * l) = (1 - tot d x) * tc (k * l) +
      ∑ i ∈ orbits d, x i * (tc ((i : ZMod d) * l) * tc (k * l)) := by
    intro l; rw [aOf_eq, add_mul, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl fun l _ => h l, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

lemma orth_orbit {i i' : ℕ} (hi : i ∈ orbits d) (hi' : i' ∈ orbits d) :
    ∑ l : ZMod d, tc ((i : ZMod d) * l) * tc ((i' : ZMod d) * l) =
      if i = i' then (d : ℝ) / mult d i else 0 := by
  rw [sum_tc_tc]
  by_cases h : i = i'
  · subst h
    have hneg : ((i : ZMod d) = -(i : ZMod d)) ↔ 2 * i = d := by
      rw [orbit_cast_eq_neg hi hi]; simp
    simp only [if_true, hneg, mult]
    by_cases h2 : 2 * i = d <;> simp [h2] <;> ring
  · have e1 : ¬ (i : ZMod d) = (i' : ZMod d) := fun h' => h ((orbit_cast_eq hi hi').mp h')
    have e2 : ¬ (i : ZMod d) = -(i' : ZMod d) := fun h' => h ((orbit_cast_eq_neg hi hi').mp h').1
    simp [h, e1, e2]

lemma sum_orbit (f : ZMod d → ℝ) (hf : ∀ k, f (-k) = f k) :
    ∑ k, f k = f 0 + ∑ i ∈ orbits d, (mult d i : ℝ) * f (i : ZMod d) := by
  have h1 : ∑ k : ZMod d, f k = ∑ n ∈ Finset.range d, f (n : ZMod d) := by
    symm
    refine Finset.sum_nbij' (fun n : ℕ => (n : ZMod d)) (fun k : ZMod d => k.val) ?_ ?_ ?_ ?_ ?_
    · intro n _; exact Finset.mem_univ _
    · intro k _; exact Finset.mem_range.mpr (ZMod.val_lt k)
    · intro n hn; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)
    · intro k _; exact ZMod.natCast_zmod_val k
    · intro n _; rfl
  have h2 : ∑ n ∈ Finset.range d, f (n : ZMod d) = f 0 + ∑ n ∈ Finset.Ioo 0 d, f (n : ZMod d) := by
    have h0 : 0 ∈ Finset.range d := Finset.mem_range.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    rw [← Finset.add_sum_erase _ _ h0]
    have : (Finset.range d).erase 0 = Finset.Ioo 0 d := by ext n; simp <;> omega
    rw [this]; simp
  have h3 : Finset.Ioo 0 d = orbits d ∪ Finset.Ioo (d / 2) d := by
    ext n; simp [orbits]; omega
  have h4 : Disjoint (orbits d) (Finset.Ioo (d / 2) d) := by
    rw [Finset.disjoint_left]; intro n hn hn'; simp [orbits] at hn hn'; omega
  have h5 : ∑ n ∈ Finset.Ioo (d / 2) d, f (n : ZMod d) =
      ∑ i ∈ (orbits d).filter (fun i => 2 * i ≠ d), f (i : ZMod d) := by
    refine Finset.sum_nbij' (fun n => d - n) (fun m => d - m) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp [orbits] at hn ⊢; omega
    · intro m hm; simp [orbits] at hm ⊢; omega
    · intro n hn; simp at hn; omega
    · intro m hm; simp [orbits] at hm; omega
    · intro n hn
      have hn' : n ≤ d := (Finset.mem_Ioo.mp hn).2.le
      rw [Nat.cast_sub hn', ZMod.natCast_self, zero_sub, hf]
  have h6 : ∑ i ∈ orbits d, (mult d i : ℝ) * f (i : ZMod d) =
      ∑ i ∈ orbits d, f (i : ZMod d) +
        ∑ i ∈ (orbits d).filter (fun i => 2 * i ≠ d), f (i : ZMod d) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold mult; by_cases h : 2 * i = d <;> simp [h] <;> ring
  rw [h1, h2, h3, Finset.sum_union h4, h5, h6]

/-- F1a: `a(x)_0 = 1`. -/
theorem F1_zero (x : ℕ → ℝ) : aOf d x 0 = 1 := by
  simp [aOf_eq, tot, tc_zero]

/-- F1b: the sine sums of `a(x)` vanish. -/
theorem F1_sin (x : ℕ → ℝ) (k : ZMod d) : ∑ l, aOf d x l * Real.sin (angle k l) = 0 := by
  simp_rw [sin_angle]
  apply sum_odd
  intro l; rw [aOf_neg, mul_neg, ts_neg]; ring

/-- F1c: the cosine sums of `a(x)`: `d (1 - t)` at `k = 0`. -/
theorem F1_cos_zero (x : ℕ → ℝ) :
    ∑ l, aOf d x l * Real.cos (angle (0 : ZMod d) l) = d * (1 - tot d x) := by
  simp_rw [cos_angle]
  rw [cosSum_aOf]
  have h : ∀ i ∈ orbits d, ∑ l : ZMod d, tc ((i : ZMod d) * l) * tc ((0 : ZMod d) * l) = 0 := by
    intro i hi; simp [tc_zero, sum_tc, orbit_ne_zero hi]
  have h2 : ∑ i ∈ orbits d, x i * ∑ l : ZMod d, tc ((i : ZMod d) * l) * tc ((0 : ZMod d) * l) = 0 :=
    Finset.sum_eq_zero (fun i hi => by rw [h i hi, mul_zero])
  rw [h2, add_zero]
  simp [tc_zero] <;> ring

/-- F1c: the cosine sums of `a(x)` at `k ≡ ±i`, `i` an orbit representative: `d x_i / m_i`. -/
theorem F1_cos_orbit (x : ℕ → ℝ) {i : ℕ} (hi : i ∈ orbits d) (k : ZMod d)
    (hk : k = (i : ZMod d) ∨ k = -(i : ZMod d)) :
    ∑ l, aOf d x l * Real.cos (angle k l) = d * x i / mult d i := by
  simp_rw [cos_angle]
  have h1 : ∑ l, aOf d x l * tc (k * l) = ∑ l, aOf d x l * tc ((i : ZMod d) * l) := by
    rcases hk with rfl | rfl
    · rfl
    · simp [neg_mul, tc_neg]
  rw [h1, cosSum_aOf, sum_tc, if_neg (orbit_ne_zero hi), mul_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · rw [orth_orbit hi hi, if_pos rfl]; ring
  · intro i' hi' hne; rw [orth_orbit hi' hi, if_neg hne, mul_zero]
  · intro h; exact absurd hi h

/-- F1d: `sqDistance a(x) = d Q(x)`. -/
theorem F1_sqDistance (x : ℕ → ℝ) : sqDistance (aOf d x) = d * Q d x := by
  have hsq : ∀ l : ZMod d, (aOf d x l - 1) ^ 2 = tot d x ^ 2 -
      2 * tot d x * ∑ i ∈ orbits d, x i * tc ((i : ZMod d) * l) +
      ∑ i ∈ orbits d, ∑ i' ∈ orbits d,
        (x i * x i') * (tc ((i : ZMod d) * l) * tc ((i' : ZMod d) * l)) := by
    intro l
    have h : aOf d x l - 1 = -tot d x + ∑ i ∈ orbits d, x i * tc ((i : ZMod d) * l) := by
      rw [aOf_eq]; ring
    have hs : (∑ i ∈ orbits d, x i * tc ((i : ZMod d) * l)) ^ 2 = ∑ i ∈ orbits d, ∑ i' ∈ orbits d,
        (x i * x i') * (tc ((i : ZMod d) * l) * tc ((i' : ZMod d) * l)) := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
    rw [h, ← hs]; ring
  have h1 : ∑ l : ZMod d, ∑ i ∈ orbits d, x i * tc ((i : ZMod d) * l) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i hi => ?_
    rw [← Finset.mul_sum, sum_tc, if_neg (orbit_ne_zero hi), mul_zero]
  have h2 : ∑ l : ZMod d, ∑ i ∈ orbits d, ∑ i' ∈ orbits d,
      (x i * x i') * (tc ((i : ZMod d) * l) * tc ((i' : ZMod d) * l)) =
      ∑ i ∈ orbits d, x i ^ 2 * ((d : ℝ) / mult d i) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · rw [← Finset.mul_sum, orth_orbit hi hi, if_pos rfl]; ring
    · intro i' hi' hne
      rw [← Finset.mul_sum, orth_orbit hi hi', if_neg (Ne.symm hne), mul_zero]
    · intro h; exact absurd hi h
  unfold sqDistance Q
  rw [Finset.sum_congr rfl fun l _ => hsq l, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, h1, h2]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_zero, sub_zero]
  rw [mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Sine sums vanishing forces symmetry. -/
lemma sum_tc_tc_k (j l : ZMod d) : ∑ k : ZMod d, tc (k * j) * tc (k * l) =
    d / 2 * ((if j = l then 1 else 0) + (if j = -l then 1 else 0)) := by
  rw [← sum_tc_tc j l]; exact Finset.sum_congr rfl fun k _ => by rw [mul_comm k j, mul_comm k l]

lemma sum_ts_ts_k (j l : ZMod d) : ∑ k : ZMod d, ts (k * j) * ts (k * l) =
    d / 2 * ((if j = l then 1 else 0) - (if j = -l then 1 else 0)) := by
  rw [← sum_ts_ts j l]; exact Finset.sum_congr rfl fun k _ => by rw [mul_comm k j, mul_comm k l]

lemma sym_of_sin {a : ZMod d → ℝ} (h : ∀ k : ZMod d, ∑ j, a j * ts (k * j) = 0) (l : ZMod d) :
    a (-l) = a l := by
  have h1 : ∑ k : ZMod d, ts (k * l) * ∑ j, a j * ts (k * j) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [h k, mul_zero]
  have h2 : ∑ k : ZMod d, ts (k * l) * ∑ j, a j * ts (k * j) =
      ∑ j, a j * (d / 2 * ((if j = l then 1 else 0) - (if j = -l then 1 else 0))) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∀ k : ZMod d, ts (k * l) * (a j * ts (k * j)) = a j * (ts (k * j) * ts (k * l)) := by
      intro k; ring
    simp_rw [this]; rw [← Finset.mul_sum, sum_ts_ts_k]
  have h3 : ∑ j, a j * (d / 2 * ((if j = l then 1 else 0) - (if j = -l then 1 else 0))) =
      d / 2 * (a l - a (-l)) := by
    have : ∀ j, a j * (d / 2 * ((if j = l then 1 else 0) - (if j = -l then 1 else 0))) =
        d / 2 * ((if j = l then a j else 0) - (if j = -l then a j else 0)) := by
      intro j; split_ifs <;> ring
    simp_rw [this, ← Finset.mul_sum, Finset.sum_sub_distrib]; simp
  have h4 : (d : ℝ) / 2 * (a l - a (-l)) = 0 := by rw [← h3, ← h2, h1]
  have hd : (d : ℝ) / 2 ≠ 0 := (div_pos dpos two_pos).ne'
  have := (mul_eq_zero.mp h4).resolve_left hd
  linarith

lemma inversion_cos {a : ZMod d → ℝ} (hs : ∀ k : ZMod d, ∑ j, a j * ts (k * j) = 0)
    (l : ZMod d) :
    a l = ∑ k : ZMod d, (1 / (d : ℝ) * ∑ j, a j * tc (k * j)) * tc (k * l) := by
  have h1 : ∀ k : ZMod d, (1 / (d : ℝ) * ∑ j, a j * tc (k * j)) * tc (k * l) =
      1 / (d : ℝ) * ∑ j, a j * (tc (k * j) * tc (k * l)) := by
    intro k; rw [mul_assoc, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∀ j : ZMod d, ∑ k : ZMod d, a j * (tc (k * j) * tc (k * l)) =
      1 / 2 * d * ((if j = l then a j else 0) + (if j = -l then a j else 0)) := by
    intro j; rw [← Finset.mul_sum, sum_tc_tc_k]; split_ifs <;> ring
  simp_rw [h2]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have := sym_of_sin hs l
  rw [this]
  have hd : (d : ℝ) ≠ 0 := dpos.ne'
  field_simp
  ring

/-- F2: a DNN vector with `a_0 = 1` is `a(x)` with `x ≥ 0` supported on the orbits. -/
theorem F2 {a : ZMod d → ℝ} (h0 : a 0 = 1) (hDNN : DNN a) :
    ∃ x : ℕ → ℝ, (∀ i, 0 ≤ x i) ∧ (∀ i, i ∉ orbits d → x i = 0) ∧ a = aOf d x := by
  have hs : ∀ k : ZMod d, ∑ j, a j * ts (k * j) = 0 := fun k => by
    have := (hDNN.2 k).1; simpa [sin_angle] using this
  obtain ⟨p, hp⟩ : ∃ p : ZMod d → ℝ, ∀ k, p k = 1 / (d : ℝ) * ∑ j, a j * tc (k * j) :=
    ⟨_, fun _ => rfl⟩
  have hp_nonneg : ∀ k, 0 ≤ p k := fun k => by
    have := (hDNN.2 k).2
    simp only [cos_angle] at this
    rw [hp]; exact mul_nonneg (by have := dpos (d := d); positivity) this
  have hp_even : ∀ k, p (-k) = p k := fun k => by simp [hp, neg_mul, tc_neg]
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, ∀ i, x i = if i ∈ orbits d then (mult d i : ℝ) * p i else 0 :=
    ⟨_, fun _ => rfl⟩
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i; rw [hx]; split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (hp_nonneg _)
    · exact le_refl 0
  · intro i hi; rw [hx, if_neg hi]
  · funext l
    have hinv : ∀ l, a l = ∑ k : ZMod d, p k * tc (k * l) := fun l => by
      rw [inversion_cos hs l]; exact Finset.sum_congr rfl fun k _ => by rw [hp]
    have hsum : ∀ l, ∑ k : ZMod d, p k * tc (k * l) =
        p 0 + ∑ i ∈ orbits d, (mult d i : ℝ) * (p i * tc ((i : ZMod d) * l)) := by
      intro l
      rw [sum_orbit (fun k => p k * tc (k * l)) (fun k => by simp [hp_even, neg_mul, tc_neg])]
      simp [tc_zero]
    have e0 := hsum 0
    rw [← hinv 0, h0] at e0
    simp only [mul_zero, tc_zero, mul_one] at e0
    have ht : tot d x = ∑ i ∈ orbits d, (mult d i : ℝ) * p i :=
      Finset.sum_congr rfl fun i hi => by rw [hx, if_pos hi]
    have hx2 : ∑ i ∈ orbits d, x i * tc ((i : ZMod d) * l) =
        ∑ i ∈ orbits d, (mult d i : ℝ) * (p i * tc ((i : ZMod d) * l)) :=
      Finset.sum_congr rfl fun i hi => by rw [hx, if_pos hi]; ring
    rw [aOf_eq, hinv l, hsum l, ht, hx2]
    linarith

/-- F3: `a(x)` is DNN when `x ≥ 0` and `t ≤ 1/2`. -/
theorem F3 {x : ℕ → ℝ} (hx : ∀ i ∈ orbits d, 0 ≤ x i) (ht : tot d x ≤ 1 / 2) :
    DNN (aOf d x) := by
  refine ⟨fun j => ?_, fun k => ⟨F1_sin x k, ?_⟩⟩
  · rw [aOf_eq]
    have h : ∑ i ∈ orbits d, x i * (-1) ≤ ∑ i ∈ orbits d, x i * tc ((i : ZMod d) * j) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (neg_one_le_tc _) (hx i hi)
    have h2 : ∑ i ∈ orbits d, x i * (-1) = -tot d x := by
      unfold tot; simp
    linarith
  · simp_rw [cos_angle]
    rw [cosSum_aOf]
    refine add_nonneg (mul_nonneg (by linarith) ?_)
      (Finset.sum_nonneg fun i hi => mul_nonneg (hx i hi) ?_)
    · rw [sum_tc]; split_ifs
      · exact dpos.le
      · exact le_refl 0
    · rw [sum_tc_tc]
      apply mul_nonneg (by have := dpos (d := d); positivity)
      split_ifs <;> norm_num

/-! ### Autocorrelation and the power spectrum -/

lemma dftPow_eq (u : ZMod d → ℝ) (k : ZMod d) :
    dftPow u k = (∑ j, u j * tc (k * j)) ^ 2 + (∑ j, u j * ts (k * j)) ^ 2 := by
  simp [dftPow, cos_angle, sin_angle]

lemma dftPow_nonneg (u : ZMod d → ℝ) (k : ZMod d) : 0 ≤ dftPow u k := by
  rw [dftPow_eq]; positivity

lemma dftPow_neg (u : ZMod d → ℝ) (k : ZMod d) : dftPow u (-k) = dftPow u k := by
  simp only [dftPow_eq, neg_mul, tc_neg, ts_neg, mul_neg, Finset.sum_neg_distrib, neg_sq]

lemma autocorr_neg (u : ZMod d → ℝ) (i : ZMod d) : autocorr u (-i) = autocorr u i := by
  unfold autocorr
  rw [← Fintype.sum_equiv (Equiv.addRight i) (fun j => u (j + i) * u (j + i + -i))
    (fun j => u j * u (j + -i)) (fun j => rfl)]
  exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]

lemma dftPow_wk (u : ZMod d → ℝ) (k : ZMod d) :
    dftPow u k = ∑ s, autocorr u s * tc (k * s) := by
  have h1 : (∑ j, u j * tc (k * j)) ^ 2 + (∑ j, u j * ts (k * j)) ^ 2 =
      ∑ j, ∑ j', u j * u j' * (tc (k * j') * tc (k * j) + ts (k * j') * ts (k * j)) := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j' _ => by ring
  have h2 : ∀ j : ZMod d,
      ∑ j', u j * u j' * (tc (k * j') * tc (k * j) + ts (k * j') * ts (k * j)) =
        ∑ s, u j * u (j + s) * tc (k * s) := by
    intro j
    rw [← Fintype.sum_equiv (Equiv.addLeft j)
      (fun s => u j * u (j + s) * (tc (k * (j + s)) * tc (k * j) + ts (k * (j + s)) * ts (k * j)))
      (fun j' => u j * u j' * (tc (k * j') * tc (k * j) + ts (k * j') * ts (k * j)))
      (fun s => rfl)]
    refine Finset.sum_congr rfl fun s _ => ?_
    have : k * (j + s) - k * j = k * s := by ring
    rw [← tc_sub, this]
  rw [dftPow_eq, h1, Finset.sum_congr rfl fun j _ => h2 j]
  unfold autocorr
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

lemma sum_dftPow (u : ZMod d → ℝ) : ∑ k, dftPow u k = d * autocorr u 0 := by
  simp_rw [dftPow_wk]
  rw [Finset.sum_comm]
  have h : ∀ s : ZMod d, ∑ k : ZMod d, autocorr u s * tc (k * s) =
      if s = 0 then d * autocorr u s else 0 := by
    intro s; rw [← Finset.mul_sum]
    have h' : ∑ k : ZMod d, tc (k * s) = if s = 0 then (d : ℝ) else 0 := by
      rw [← sum_tc s]; exact Finset.sum_congr rfl fun k _ => by rw [mul_comm]
    rw [h']; split_ifs <;> ring
  simp_rw [h]; simp

lemma autocorr_eq (u : ZMod d → ℝ) (i : ZMod d) :
    (d : ℝ) * autocorr u i = ∑ k, dftPow u k * tc (k * i) := by
  simp_rw [dftPow_wk, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ s : ZMod d, ∑ k : ZMod d, autocorr u s * tc (k * s) * tc (k * i) =
      d / 2 * ((if s = i then autocorr u s else 0) + (if s = -i then autocorr u s else 0)) := by
    intro s
    have h' : ∀ k : ZMod d, autocorr u s * tc (k * s) * tc (k * i) =
        autocorr u s * (tc (k * s) * tc (k * i)) := fun k => by ring
    simp_rw [h']; rw [← Finset.mul_sum, sum_tc_tc_k]; split_ifs <;> ring
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [autocorr_neg]; ring

lemma xOf_orbit (u : ZMod d → ℝ) (i : ℕ) :
    xOf d u i = mult d i * dftPow u i / ∑ k, dftPow u k := by
  unfold xOf mult
  by_cases h : 2 * i = d
  · simp [h]
  · simp [h, dftPow_neg] <;> ring

/-- F4a: `A_u(0) = ‖u‖²`. -/
theorem F4_zero (u : ZMod d → ℝ) : autocorr u 0 = ∑ j, u j ^ 2 := by
  simp [autocorr, sq]

lemma autocorr_zero_pos {u : ZMod d → ℝ} (hu : u ≠ 0) : 0 < autocorr u 0 := by
  rw [F4_zero]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  have hj' : u j ≠ 0 := hj
  exact lt_of_lt_of_le (by positivity : 0 < u j ^ 2)
    (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ j))

lemma sum_dftPow_pos {u : ZMod d → ℝ} (hu : u ≠ 0) : 0 < ∑ k, dftPow u k := by
  rw [sum_dftPow]; exact mul_pos dpos (autocorr_zero_pos hu)

/-- F4b: for `u ≠ 0`, `A_u / ‖u‖² = a(x(u))`. -/
theorem F4_autocorr {u : ZMod d → ℝ} (hu : u ≠ 0) (i : ZMod d) :
    autocorr u i / autocorr u 0 = aOf d (xOf d u) i := by
  have hd : (d : ℝ) ≠ 0 := dpos.ne'
  have hA0 : 0 < autocorr u 0 := autocorr_zero_pos hu
  have hD : ∑ k, dftPow u k = d * autocorr u 0 := sum_dftPow u
  have hD2 : ∑ k, dftPow u k = dftPow u 0 + ∑ i' ∈ orbits d, (mult d i' : ℝ) * dftPow u i' :=
    sum_orbit (dftPow u) (dftPow_neg u)
  have hAi : (d : ℝ) * autocorr u i = dftPow u 0 +
      ∑ i' ∈ orbits d, (mult d i' : ℝ) * (dftPow u i' * tc ((i' : ZMod d) * i)) := by
    rw [autocorr_eq u i, sum_orbit (fun k => dftPow u k * tc (k * i))
      (fun k => by simp [dftPow_neg, neg_mul, tc_neg])]
    simp [tc_zero]
  have hDpos : 0 < ∑ k, dftPow u k := by rw [hD]; exact mul_pos dpos hA0
  have ht : tot d (xOf d u) =
      (∑ i' ∈ orbits d, (mult d i' : ℝ) * dftPow u i') / ∑ k, dftPow u k := by
    unfold tot; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i' _ => xOf_orbit u i'
  have hs : ∑ i' ∈ orbits d, xOf d u i' * tc ((i' : ZMod d) * i) =
      (∑ i' ∈ orbits d, (mult d i' : ℝ) * (dftPow u i' * tc ((i' : ZMod d) * i))) /
        ∑ k, dftPow u k := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [xOf_orbit]; ring
  rw [aOf_eq, ht, hs]
  have e : autocorr u i / autocorr u 0 = (d * autocorr u i) / (d * autocorr u 0) :=
    (mul_div_mul_left _ _ hd).symm
  rw [e, hAi, ← hD, hD2]
  rw [hD2] at hDpos
  field_simp
  ring

/-- F4c: `x(u) ≥ 0`. -/
theorem F4_nonneg (u : ZMod d → ℝ) (i : ℕ) : 0 ≤ xOf d u i := by
  unfold xOf
  apply div_nonneg
  · split_ifs
    · exact dftPow_nonneg _ _
    · exact add_nonneg (dftPow_nonneg _ _) (dftPow_nonneg _ _)
  · exact Finset.sum_nonneg fun k _ => dftPow_nonneg _ _

lemma inversion_real (u : ZMod d → ℝ) (l : ZMod d) :
    u l = ∑ k : ZMod d, (1 / (d : ℝ)) * ((∑ j, u j * tc (k * j)) * tc (k * l) +
      (∑ j, u j * ts (k * j)) * ts (k * l)) := by
  have hd : (d : ℝ) ≠ 0 := dpos.ne'
  have h1 : ∀ k : ZMod d, (∑ j, u j * tc (k * j)) * tc (k * l) +
      (∑ j, u j * ts (k * j)) * ts (k * l) =
      ∑ j, u j * (tc (k * j) * tc (k * l) + ts (k * j) * ts (k * l)) := by
    intro k
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∀ j : ZMod d, ∑ k : ZMod d, u j * (tc (k * j) * tc (k * l) + ts (k * j) * ts (k * l)) =
      d * (if j = l then u j else 0) := by
    intro j
    rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_tc_tc_k, sum_ts_ts_k]
    split_ifs <;> ring
  simp_rw [h2]
  rw [← Finset.mul_sum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hd, one_mul]

/-! ### Fourier coefficients of `u_z` and the masses `x(u_z)` -/

lemma mult_pos_f {i : ℕ} : (0 : ℝ) < mult d i := by
  unfold mult; split_ifs <;> norm_num

lemma ts_half {i : ℕ} (hi : i ∈ orbits d) (h : 2 * i = d) (j : ZMod d) :
    ts ((i : ZMod d) * j) = 0 := by
  have e : (i : ZMod d) = -(i : ZMod d) := (orbit_cast_eq_neg hi hi).mpr ⟨rfl, h⟩
  have h2 : ts ((i : ZMod d) * j) = - ts ((i : ZMod d) * j) := by
    conv_lhs => rw [e]
    rw [neg_mul, ts_neg]
  linarith

lemma evec_nonneg (S : Finset ℕ) (z : ℕ → ℝ × ℝ) (i : ℕ) : 0 ≤ evec d S z i := by
  unfold evec power
  split_ifs
  · have := (mult_pos_f (d := d) (i := i)).le; positivity
  · exact le_refl 0

lemma coef_cos {S : Finset ℕ} (hS : S ⊆ orbits d) {z : ℕ → ℝ × ℝ} {i : ℕ} (hi : i ∈ orbits d) :
    ∑ j : ZMod d, sample d S z j * tc ((i : ZMod d) * j) =
      if i ∈ S then d * (z i).1 / mult d i else 0 := by
  have h1 : ∀ j : ZMod d, sample d S z j * tc ((i : ZMod d) * j) = tc ((i : ZMod d) * j) +
      ∑ i' ∈ S, ((z i').1 * (tc ((i' : ZMod d) * j) * tc ((i : ZMod d) * j)) +
        (z i').2 * (ts ((i' : ZMod d) * j) * tc ((i : ZMod d) * j))) := by
    intro j
    rw [sample_eq, add_mul, one_mul, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun i' _ => by unfold phi; ring
  have h2 : ∀ i' ∈ S, ∑ j : ZMod d, ((z i').1 * (tc ((i' : ZMod d) * j) * tc ((i : ZMod d) * j)) +
      (z i').2 * (ts ((i' : ZMod d) * j) * tc ((i : ZMod d) * j))) =
        if i' = i then (z i').1 * (d / mult d i') else 0 := by
    intro i' hi'
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, orth_orbit (hS hi') hi,
      sum_ts_tc]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, sum_tc,
    if_neg (orbit_ne_zero hi), zero_add, Finset.sum_comm, Finset.sum_congr rfl h2]
  by_cases hiS : i ∈ S
  · rw [Finset.sum_eq_single_of_mem i hiS (fun i' _ hne => if_neg hne), if_pos rfl, if_pos hiS]
    ring
  · rw [if_neg hiS]
    exact Finset.sum_eq_zero fun i' hi' => if_neg (fun (h : i' = i) => hiS (h ▸ hi'))

lemma coef_sin {S : Finset ℕ} (hS : S ⊆ orbits d) {z : ℕ → ℝ × ℝ} (hz : z ∈ CoefSpace d S)
    {i : ℕ} (hi : i ∈ orbits d) :
    ∑ j : ZMod d, sample d S z j * ts ((i : ZMod d) * j) =
      if i ∈ S then d * (z i).2 / mult d i else 0 := by
  have h1 : ∀ j : ZMod d, sample d S z j * ts ((i : ZMod d) * j) = ts ((i : ZMod d) * j) +
      ∑ i' ∈ S, ((z i').1 * (tc ((i' : ZMod d) * j) * ts ((i : ZMod d) * j)) +
        (z i').2 * (ts ((i' : ZMod d) * j) * ts ((i : ZMod d) * j))) := by
    intro j
    rw [sample_eq, add_mul, one_mul, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun i' _ => by unfold phi; ring
  have h2 : ∀ i' ∈ S, ∑ j : ZMod d, ((z i').1 * (tc ((i' : ZMod d) * j) * ts ((i : ZMod d) * j)) +
      (z i').2 * (ts ((i' : ZMod d) * j) * ts ((i : ZMod d) * j))) =
        if i' = i then (z i').2 * (d / mult d i') else 0 := by
    intro i' hi'
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_tc_ts, sum_ts_ts]
    by_cases h : i' = i
    · subst i'
      have hneg : ((i : ZMod d) = -(i : ZMod d)) ↔ 2 * i = d := by
        rw [orbit_cast_eq_neg hi hi]; simp
      simp only [if_true, hneg, mult]
      by_cases h2 : 2 * i = d
      · simp [h2, hz.2 i hi' h2]
      · simp [h2]
    · have e1 : ¬ (i' : ZMod d) = (i : ZMod d) := fun h' => h ((orbit_cast_eq (hS hi') hi).mp h')
      have e2 : ¬ (i' : ZMod d) = -(i : ZMod d) :=
        fun h' => h ((orbit_cast_eq_neg (hS hi') hi).mp h').1
      simp [h, e1, e2]
  have h3 : ∑ j : ZMod d, ts ((i : ZMod d) * j) = 0 := sum_ts _
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, h3, zero_add,
    Finset.sum_comm, Finset.sum_congr rfl h2]
  by_cases hiS : i ∈ S
  · rw [Finset.sum_eq_single_of_mem i hiS (fun i' _ hne => if_neg hne), if_pos rfl, if_pos hiS]
    ring
  · rw [if_neg hiS]
    exact Finset.sum_eq_zero fun i' hi' => if_neg (fun (h : i' = i) => hiS (h ▸ hi'))

lemma dftPow_sample {S : Finset ℕ} (hS : S ⊆ orbits d) {z : ℕ → ℝ × ℝ} (hz : z ∈ CoefSpace d S)
    {i : ℕ} (hi : i ∈ orbits d) :
    dftPow (sample d S z) i =
      if i ∈ S then ((d : ℝ) / mult d i) ^ 2 * ((z i).1 ^ 2 + (z i).2 ^ 2) else 0 := by
  rw [dftPow_eq, coef_cos hS hi, coef_sin hS hz hi]
  split_ifs
  · ring
  · simp

lemma dftPow_smul (u : ZMod d → ℝ) (c : ℝ) (k : ZMod d) :
    dftPow (fun j => c * u j) k = c ^ 2 * dftPow u k := by
  simp only [dftPow_eq, mul_assoc, ← Finset.mul_sum]; ring

lemma xOf_smul (u : ZMod d → ℝ) {c : ℝ} (hc : c ≠ 0) (i : ℕ) :
    xOf d (fun j => c * u j) i = xOf d u i := by
  rw [xOf_orbit, xOf_orbit]
  simp only [dftPow_smul, ← Finset.mul_sum]
  rw [show (mult d i : ℝ) * (c ^ 2 * dftPow u i) = c ^ 2 * (mult d i * dftPow u i) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

lemma xOf_sample {S : Finset ℕ} (hS : S ⊆ orbits d) {z : ℕ → ℝ × ℝ} (hz : z ∈ CoefSpace d S)
    {i : ℕ} (hi : i ∈ orbits d) : xOf d (sample d S z) i = gen S (evec d S z) i := by
  have hE : 0 ≤ ∑ j ∈ S, evec d S z j := Finset.sum_nonneg fun j _ => evec_nonneg _ _ _
  have hd := dpos (d := d)
  have hm : (0 : ℝ) < mult d i := mult_pos_f
  rw [xOf_orbit, sum_dftPow, F4_zero, F6_sq hS hz, dftPow_sample hS hz hi]
  unfold gen
  generalize hEd : ∑ j ∈ S, evec d S z j = E at hE ⊢
  by_cases hiS : i ∈ S
  · have hev : evec d S z i = ((z i).1 ^ 2 + (z i).2 ^ 2) / mult d i := by
      simp [evec, hiS, power]
    rw [if_pos hiS, hev]
    have hE1 : (0 : ℝ) < 1 + E := by linarith
    field_simp
  · have hev : evec d S z i = 0 := by simp [evec, hiS]
    rw [if_neg hiS, hev]; simp

/-- F5: a nonnegative `u ≠ 0` whose masses `x(u)` are supported in `S` is `(∑u/d) · u_z` for some
`z ∈ P_S`, and `x(u) = v(e(z))` on the orbits. -/
theorem F5 {u : ZMod d → ℝ} {S : Finset ℕ} (hS : S ⊆ orbits d) (hu0 : ∀ j, 0 ≤ u j) (hu : u ≠ 0)
    (hsupp : ∀ i ∈ orbits d, i ∉ S → xOf d u i = 0) :
    ∃ z ∈ PS d S, (∀ j, u j = (∑ k, u k) / d * sample d S z j) ∧
      ∀ i ∈ orbits d, xOf d u i = gen S (evec d S z) i := by
  have hd : (d : ℝ) ≠ 0 := dpos.ne'
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ k, u k := ⟨_, rfl⟩
  have hspos : 0 < s := by
    rw [hs]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
    have hj' : u j ≠ 0 := hj
    exact lt_of_lt_of_le (lt_of_le_of_ne (hu0 j) (Ne.symm hj'))
      (Finset.single_le_sum (fun k _ => hu0 k) (Finset.mem_univ j))
  obtain ⟨a, ha⟩ : ∃ a : ZMod d → ℝ, ∀ k, a k = ∑ j, u j * tc (k * j) := ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ZMod d → ℝ, ∀ k, b k = ∑ j, u j * ts (k * j) := ⟨_, fun _ => rfl⟩
  have ha0 : a 0 = s := by rw [ha, hs]; simp [tc_zero]
  have hbhalf : ∀ i ∈ orbits d, 2 * i = d → b i = 0 := fun i hi h => by
    rw [hb]; exact Finset.sum_eq_zero fun j _ => by rw [ts_half hi h, mul_zero]
  have hdp : ∀ k, dftPow u k = a k ^ 2 + b k ^ 2 := fun k => by rw [dftPow_eq, ha, hb]
  have hD : 0 < ∑ k, dftPow u k := sum_dftPow_pos hu
  have hzero : ∀ i ∈ orbits d, i ∉ S → a i = 0 ∧ b i = 0 := by
    intro i hi hiS
    have h := hsupp i hi hiS
    rw [xOf_orbit, div_eq_zero_iff] at h
    rcases h with h | h
    · have hP : dftPow u i = 0 := by
        rcases mul_eq_zero.mp h with h' | h'
        · exact absurd h' (mult_pos_f (d := d) (i := i)).ne'
        · exact h'
      rw [hdp] at hP
      have h1 : a i ^ 2 = 0 := by nlinarith [sq_nonneg (a i), sq_nonneg (b i)]
      have h2 : b i ^ 2 = 0 := by nlinarith [sq_nonneg (a i), sq_nonneg (b i)]
      exact ⟨pow_eq_zero_iff (by norm_num) |>.mp h1, pow_eq_zero_iff (by norm_num) |>.mp h2⟩
    · exact absurd h hD.ne'
  have hinv : ∀ l : ZMod d, u l = 1 / (d : ℝ) * (s + ∑ i ∈ S, (mult d i : ℝ) *
      (a i * tc ((i : ZMod d) * l) + b i * ts ((i : ZMod d) * l))) := by
    intro l
    have heven : ∀ k : ZMod d, a (-k) * tc (-k * l) + b (-k) * ts (-k * l) =
        a k * tc (k * l) + b k * ts (k * l) := by
      intro k
      have h1 : a (-k) = a k := by rw [ha, ha]; simp [neg_mul, tc_neg]
      have h2 : b (-k) = - b k := by
        rw [hb, hb]; simp [neg_mul, ts_neg, Finset.sum_neg_distrib]
      rw [h1, h2, neg_mul, tc_neg, ts_neg]; ring
    have h3 : u l = 1 / (d : ℝ) * (s + ∑ i ∈ orbits d, (mult d i : ℝ) *
        (a i * tc ((i : ZMod d) * l) + b i * ts ((i : ZMod d) * l))) := by
      rw [inversion_real u l]
      simp_rw [← ha, ← hb]
      rw [← Finset.mul_sum, sum_orbit (fun k => a k * tc (k * l) + b k * ts (k * l)) heven]
      simp [ha0, tc_zero, ts_zero]
    rw [h3]
    congr 2
    exact (Finset.sum_subset hS (fun i hi hn => by
      rw [(hzero i hi hn).1, (hzero i hi hn).2]; simp)).symm
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℝ × ℝ, ∀ i, z i = if i ∈ S then
      ((mult d i : ℝ) * a i / s, (mult d i : ℝ) * b i / s) else 0 := ⟨_, fun _ => rfl⟩
  have hzC : z ∈ CoefSpace d S := by
    refine ⟨fun i hi => by rw [hz, if_neg hi], fun i hi h2 => ?_⟩
    rw [hz, if_pos hi]; simp [hbhalf i (hS hi) h2]
  have hu_eq : ∀ j, u j = s / d * sample d S z j := by
    intro j
    have hphi : ∑ i ∈ S, phi z i j = (1 / s) * ∑ i ∈ S, (mult d i : ℝ) *
        (a i * tc ((i : ZMod d) * j) + b i * ts ((i : ZMod d) * j)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
      rw [phi, hz, if_pos hi]; dsimp only; ring
    rw [hinv j, sample_eq, hphi]
    field_simp
  have hsd : 0 < s / (d : ℝ) := div_pos hspos dpos
  refine ⟨z, ⟨hzC, fun j => ?_⟩, ?_, ?_⟩
  · have h := hu0 j
    rw [hu_eq j] at h
    exact (mul_nonneg_iff_of_pos_left hsd).mp h
  · intro j; rw [← hs]; exact hu_eq j
  · intro i hi
    have h : u = fun j => s / d * sample d S z j := funext hu_eq
    rw [h, xOf_smul _ hsd.ne']
    exact xOf_sample hS hzC hi

/-- F6c: for `z ∈ P_S`, `A_{u_z} / ‖u_z‖² = a(v(e(z)))`. -/
theorem F6_autocorr {S : Finset ℕ} (hS : S ⊆ orbits d) {z : ℕ → ℝ × ℝ} (hz : z ∈ PS d S)
    (i : ZMod d) :
    autocorr (sample d S z) i / autocorr (sample d S z) 0 = aOf d (gen S (evec d S z)) i := by
  have hu : sample d S z ≠ 0 := by
    intro h
    have hpos : (0 : ℝ) < ∑ j, sample d S z j := by rw [F6_sum hS hz.1]; exact dpos
    rw [h] at hpos
    simp at hpos
  rw [F4_autocorr hu, aOf_eq, aOf_eq]
  have htot : tot d (xOf d (sample d S z)) = tot d (gen S (evec d S z)) :=
    Finset.sum_congr rfl fun i hi => xOf_sample hS hz.1 hi
  rw [htot]
  congr 1
  exact Finset.sum_congr rfl fun i' hi' => by rw [xOf_sample hS hz.1 hi']

/-! ### F7, F8 -/


/-! ### F7: masses of a completely positive `a(x)` -/

lemma aOf_comb {ι : Type*} (s : Finset ι) (μ : ι → ℝ) (hμ : ∑ t ∈ s, μ t = 1) (y : ι → ℕ → ℝ)
    (l : ZMod d) :
    aOf d (fun i => ∑ t ∈ s, μ t * y t i) l = ∑ t ∈ s, μ t * aOf d (y t) l := by
  have e1 : ∑ i ∈ orbits d, ∑ t ∈ s, μ t * y t i = ∑ t ∈ s, μ t * ∑ i ∈ orbits d, y t i := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
  have e2 : ∑ i ∈ orbits d, (∑ t ∈ s, μ t * y t i) * tc ((i : ZMod d) * l) =
      ∑ t ∈ s, μ t * ∑ i ∈ orbits d, y t i * tc ((i : ZMod d) * l) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [aOf_eq]
  simp only [aOf_eq, tot]
  rw [e1, e2]
  simp_rw [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, hμ]

lemma sum_reindex {m n : ℕ} (u : Fin m → ZMod d → ℝ) (e : Fin n ≃ {t : Fin m // u t ≠ 0})
    (G : Fin m → ℝ) (hG : ∀ t, u t = 0 → G t = 0) :
    ∑ k : Fin n, G (e k).1 = ∑ t, G t := by
  rw [Equiv.sum_comp e (fun t => G t.1)]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun t => u t ≠ 0)) (by simp) G]
  exact Finset.sum_filter_of_ne (fun t _ hGt => by
    by_contra h; exact hGt (hG t h))

/-- F7: `CP a(x)` gives masses `x` as a convex combination of the `x(u_t)`, `u_t ≥ 0`, `u_t ≠ 0`,
with weights `μ_t = ‖u_t‖²` (F7; uses that `x ↦ a(x)` is affine and injective on the
orbits). -/
theorem F7 {x : ℕ → ℝ} (hCP : CP (aOf d x)) :
    ∃ (m : ℕ) (u : Fin m → ZMod d → ℝ) (μ : Fin m → ℝ),
      (∀ t, u t ≠ 0) ∧ (∀ t j, 0 ≤ u t j) ∧ (∀ t, 0 ≤ μ t) ∧ ∑ t, μ t = 1 ∧
      ∀ i ∈ orbits d, x i = ∑ t, μ t * xOf d (u t) i := by
  obtain ⟨m, u, hu0, hcp⟩ := hCP
  have hz : ∀ t i, u t = 0 → autocorr (u t) i = 0 := fun t i h => by simp [autocorr, h]
  have hcp' : ∀ l, aOf d x l = ∑ t, autocorr (u t) l := hcp
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty (Fin n ≃ {t : Fin m // u t ≠ 0}) :=
    ⟨_, ⟨(Fintype.equivFin _).symm⟩⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → ℝ, ∀ k, μ k = autocorr (u (e k).1) 0 := ⟨_, fun _ => rfl⟩
  have hμ1 : ∑ k, μ k = 1 := by
    simp_rw [hμ]
    rw [sum_reindex u e (fun t => autocorr (u t) 0) (fun t h => hz t 0 h), ← hcp' 0]
    exact F1_zero x
  refine ⟨n, fun k => u (e k).1, μ, fun k => (e k).2, fun k j => hu0 _ j,
    fun k => ?_, hμ1, ?_⟩
  · rw [hμ, F4_zero]; positivity
  · intro i hi
    have hay : ∀ l, aOf d x l = aOf d (fun i => ∑ k, μ k * xOf d (u (e k).1) i) l := by
      intro l
      rw [aOf_comb Finset.univ μ hμ1]
      have h : ∀ k ∈ Finset.univ, μ k * aOf d (xOf d (u (e k).1)) l = autocorr (u (e k).1) l := by
        intro k _
        rw [← F4_autocorr (e k).2 l, hμ k]
        have hne := (autocorr_zero_pos (e k).2).ne'
        field_simp
      rw [Finset.sum_congr rfl h, sum_reindex u e (fun t => autocorr (u t) l)
        (fun t h => hz t l h), hcp' l]
    have h1 := F1_cos_orbit x hi (i : ZMod d) (Or.inl rfl)
    have h2 := F1_cos_orbit (fun i => ∑ k, μ k * xOf d (u (e k).1) i) hi (i : ZMod d) (Or.inl rfl)
    have h1' : ∑ l, aOf d x l * Real.cos (angle (i : ZMod d) l) =
        ∑ l, aOf d (fun i => ∑ k, μ k * xOf d (u (e k).1) i) l * Real.cos (angle (i : ZMod d) l) :=
      Finset.sum_congr rfl fun l _ => by rw [hay l]
    have h3 := h1.symm.trans (h1'.trans h2)
    exact mul_left_cancel₀ dpos.ne' ((div_left_inj' (mult_pos_f (d := d) (i := i)).ne').mp h3)

/-! ### F8: generators are completely positive and CP is convex -/

lemma aOf_zero : aOf d (0 : ℕ → ℝ) = fun _ => 1 := by
  funext l; simp [aOf_eq, tot]

lemma CP_one : CP (fun _ : ZMod d => (1 : ℝ)) := by
  have hd : (d : ℝ) ≠ 0 := dpos.ne'
  refine ⟨1, fun _ _ => 1 / Real.sqrt d, fun _ _ => by positivity, fun i => ?_⟩
  have h : (1 / Real.sqrt d) * (1 / Real.sqrt d) = 1 / (d : ℝ) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (Nat.cast_nonneg d)]
  rw [Fin.sum_univ_one]
  simp only [h, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp

lemma CP_mix {a b : ZMod d → ℝ} (ha : CP a) (hb : CP b) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    CP (fun i => α * a i + β * b i) := by
  obtain ⟨m, u, hu0, hu⟩ := ha
  obtain ⟨n, v, hv0, hv⟩ := hb
  refine ⟨m + n, Fin.append (fun t j => Real.sqrt α * u t j) (fun t j => Real.sqrt β * v t j),
    ?_, ?_⟩
  · intro t j
    induction t using Fin.addCases with
    | left t => rw [Fin.append_left]; exact mul_nonneg (Real.sqrt_nonneg _) (hu0 t j)
    | right t => rw [Fin.append_right]; exact mul_nonneg (Real.sqrt_nonneg _) (hv0 t j)
  · intro i
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [hu i, hv i, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show Real.sqrt α * u t j * (Real.sqrt α * u t (j + i)) =
        (Real.sqrt α * Real.sqrt α) * (u t j * u t (j + i)) by ring, Real.mul_self_sqrt hα]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show Real.sqrt β * v t j * (Real.sqrt β * v t (j + i)) =
        (Real.sqrt β * Real.sqrt β) * (v t j * v t (j + i)) by ring, Real.mul_self_sqrt hβ]

lemma CP_convex : Convex ℝ {x : ℕ → ℝ | CP (aOf d x)} := by
  intro x hx y hy α β hα hβ hαβ
  have h : aOf d (α • x + β • y) = fun l => α * aOf d x l + β * aOf d y l := by
    funext l
    simp only [aOf_eq, tot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    linear_combination (-1 : ℝ) * hαβ
  show CP (aOf d (α • x + β • y))
  rw [h]; exact CP_mix hx hy hα hβ

lemma CP_of_nonneg {u : ZMod d → ℝ} (hu0 : ∀ j, 0 ≤ u j) (hu : u ≠ 0) :
    CP (fun i => autocorr u i / autocorr u 0) := by
  have hA := autocorr_zero_pos hu
  refine ⟨1, fun _ j => u j / Real.sqrt (autocorr u 0),
    fun _ j => div_nonneg (hu0 j) (Real.sqrt_nonneg _), fun i => ?_⟩
  have h : ∀ j : ZMod d, u j / Real.sqrt (autocorr u 0) * (u (j + i) / Real.sqrt (autocorr u 0)) =
      u j * u (j + i) / autocorr u 0 := by
    intro j; rw [div_mul_div_comm, Real.mul_self_sqrt hA.le]
  simp only [Fin.sum_univ_one, h]
  rw [← Finset.sum_div]
  rfl

lemma CP_gen {S : Finset ℕ} (hS : S ⊆ orbits d) {e : ℕ → ℝ} (he : e ∈ E d S) :
    CP (aOf d (gen S e)) := by
  simp only [E, Finset.mem_image, Finset.mem_filter] at he
  obtain ⟨I, ⟨_, hsel, hnn⟩, rfl⟩ := he
  have hz : vertexOf d S I ∈ CoefSpace d S := by
    have hex := hsel.2
    unfold vertexOf
    rw [dif_pos hex]
    exact hex.exists.choose_spec.1
  have hzP : vertexOf d S I ∈ PS d S := ⟨hz, hnn⟩
  have hu : sample d S (vertexOf d S I) ≠ 0 := by
    intro h
    have hpos : (0 : ℝ) < ∑ j, sample d S (vertexOf d S I) j := by
      rw [F6_sum hS hz]; exact dpos
    rw [h] at hpos
    simp at hpos
  have hfun : aOf d (gen S (evec d S (vertexOf d S I))) =
      fun i => autocorr (sample d S (vertexOf d S I)) i /
        autocorr (sample d S (vertexOf d S I)) 0 :=
    funext fun i => (F6_autocorr hS hzP i).symm
  rw [hfun]
  exact CP_of_nonneg hnn hu

/-- F8: `a(x)` is CP whenever `x` lies in the convex hull of `0` and the generators. -/
theorem F8 {x : ℕ → ℝ} (hx : x ∈ convexHull ℝ (insert (0 : ℕ → ℝ) (gens d))) :
    CP (aOf d x) := by
  have hsub : insert (0 : ℕ → ℝ) (gens d) ⊆ {x | CP (aOf d x)} := by
    intro g hg
    rcases hg with rfl | ⟨S, hS, _, e, he, rfl⟩
    · show CP (aOf d 0)
      rw [aOf_zero]; exact CP_one
    · exact CP_gen hS he
  exact convexHull_min hsub CP_convex hx
