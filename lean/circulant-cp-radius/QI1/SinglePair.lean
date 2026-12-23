import QI1.Records
import QI1.Polytope
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # The single-pair record (R3) -/

open Finset

noncomputable section
open scoped Classical

namespace QI1

variable {d : ℕ} [NeZero d]

theorem cos_pi_div_pos (hd : 5 ≤ d) : 0 < Real.cos (Real.pi / d) := by
  have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · have : 0 < Real.pi / d := by positivity
    linarith [Real.pi_pos]
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]

/-- R3a: every `z ∈ P_{{1}}` has `α² + β² ≤ sec²(π/d)` (nearest sample angle). -/
theorem R3_sec (hd : 5 ≤ d) {z : ℕ → ℝ × ℝ} (hz : z ∈ PS d {1}) :
    (z 1).1 ^ 2 + (z 1).2 ^ 2 ≤ 1 / Real.cos (Real.pi / d) ^ 2 := by
  have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hc := cos_pi_div_pos hd
  set c := Real.cos (Real.pi / d) with hcdef
  set cx : ℂ := ⟨(z 1).1, (z 1).2⟩ with hcx
  set r := ‖cx‖ with hr
  set φ := Complex.arg cx with hφ
  have hα : (z 1).1 = r * Real.cos φ := (Complex.norm_mul_cos_arg cx).symm
  have hβ : (z 1).2 = r * Real.sin φ := (Complex.norm_mul_sin_arg cx).symm
  have hr0 : 0 ≤ r := norm_nonneg _
  -- the nearest sample angle
  set t : ℝ := (φ + Real.pi) * d / (2 * Real.pi) with ht
  set n : ℤ := ⌊t + 1 / 2⌋ with hn
  have hn1 : (n : ℝ) ≤ t + 1 / 2 := Int.floor_le _
  have hn2 : t + 1 / 2 < n + 1 := Int.lt_floor_add_one _
  set j : ZMod d := (n : ZMod d) with hj
  have hval : ((j.val : ℤ)) = n % d := ZMod.val_intCast n
  have hq : (j.val : ℝ) = n - d * ((n / d : ℤ) : ℝ) := by
    have : (j.val : ℤ) = n - d * (n / d) := by rw [hval]; exact Int.emod_def n d
    exact_mod_cast this
  have h1val : (1 : ZMod d).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hsample := hz.2 j
  simp only [sample, Finset.sum_singleton, angle, Nat.cast_one, h1val, mul_one] at hsample
  set θ : ℝ := 2 * Real.pi * (j.val : ℝ) / d with hθ
  have hcosθ : (z 1).1 * Real.cos θ + (z 1).2 * Real.sin θ = r * Real.cos (θ - φ) := by
    rw [Real.cos_sub, hα, hβ]; ring
  set diff : ℝ := 2 * Real.pi * n / d - φ - Real.pi with hdiff
  have hθφ : Real.cos (θ - φ) = - Real.cos diff := by
    have : θ - φ = (diff + Real.pi) + ((n / d : ℤ) : ℝ) * (-(2 * Real.pi)) := by
      rw [hθ, hq, hdiff]; field_simp; ring
    rw [this, show ((n / d : ℤ) : ℝ) * (-(2 * Real.pi)) = -(((n / d : ℤ) : ℝ) * (2 * Real.pi)) by ring,
      ← sub_eq_add_neg, Real.cos_sub_int_mul_two_pi, Real.cos_add_pi]
  have hdiffeq : diff = 2 * Real.pi / d * (n - t) := by
    rw [hdiff, ht]; field_simp; ring
  have hdiffabs : |diff| ≤ Real.pi / d := by
    rw [hdiffeq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / d)]
    have : |(n : ℝ) - t| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    calc 2 * Real.pi / d * |(n : ℝ) - t| ≤ 2 * Real.pi / d * (1 / 2) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = Real.pi / d := by ring
  have hcosd : c ≤ Real.cos diff := by
    rw [← Real.cos_abs diff]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by
      rw [div_le_iff₀ hdpos]; nlinarith [Real.pi_pos]) hdiffabs
  rw [hcosθ, hθφ] at hsample
  have hrc : r * c ≤ 1 := by nlinarith
  have hsq : (z 1).1 ^ 2 + (z 1).2 ^ 2 = r ^ 2 := by
    rw [hα, hβ]; nlinarith [Real.sin_sq_add_cos_sq φ]
  rw [hsq, le_div_iff₀ (pow_pos hc 2)]
  nlinarith [mul_nonneg hr0 hc.le]

/-- R3b: the single-pair record: records exist and `L ≥ (2/3)(1 + 2cos²(π/d))² > 4(d-1)/d`
(through the largest entry of the nonempty `E_{{1}}`). -/
theorem R3_records (hd : 5 ≤ d) :
    (records d).Nonempty ∧
      2 / 3 * (1 + 2 * Real.cos (Real.pi / d) ^ 2) ^ 2 ≤ Lmax d ∧
      4 * ((d : ℝ) - 1) / d < 2 / 3 * (1 + 2 * Real.cos (Real.pi / d) ^ 2) ^ 2 := by
  have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hc := cos_pi_div_pos hd
  set c := Real.cos (Real.pi / d) with hcdef
  have h1 : (1 : ℕ) ∈ orbits d := by simp only [orbits, Finset.mem_Icc]; omega
  have hS : ({1} : Finset ℕ) ⊆ orbits d := Finset.singleton_subset_iff.2 h1
  have hmult : mult d 1 = 2 := by unfold mult; rw [if_neg (by omega)]
  obtain ⟨e0, he0, hmax⟩ := Finset.exists_max_image (E d {1}) (fun e => e 1) (P5_axis_nonempty h1)
  have hpos : 0 < e0 1 := P5_axis_pos h1 he0
  obtain ⟨z, hz, hez⟩ := E_subset_evec he0
  have hsec := R3_sec hd hz
  have he1 : e0 1 = ((z 1).1 ^ 2 + (z 1).2 ^ 2) / 2 := by
    rw [hez]; simp [evec, power, hmult]
  have hb : 2 * c ^ 2 ≤ 1 / e0 1 := by
    rw [le_div_iff₀ hpos, he1]
    have hc2 := pow_pos hc 2
    rw [le_div_iff₀ hc2] at hsec
    nlinarith
  set w : ℝ := 1 / e0 1 with hw
  have hwpos : 0 < w := by positivity
  let w0 : ℕ → ℝ := fun i => if i = 1 then w else 0
  have hprops : (∀ i ∉ ({1} : Finset ℕ), w0 i = 0) ∧ ∀ e ∈ ({e0} : Finset (ℕ → ℝ)), dot {1} e w0 = 1 := by
    refine ⟨fun i hi => by simp at hi; simp [w0, hi], fun e he => ?_⟩
    rw [Finset.mem_singleton.1 he]
    simp [dot, w0, hw, hpos.ne']
  have hex : ∃! v : ℕ → ℝ, (∀ i ∉ ({1} : Finset ℕ), v i = 0) ∧ ∀ e ∈ ({e0} : Finset (ℕ → ℝ)), dot {1} e v = 1 := by
    refine ⟨w0, hprops, fun v ⟨hv0, hv1⟩ => ?_⟩
    funext i
    by_cases hi : i = 1
    · subst hi
      have := hv1 e0 (Finset.mem_singleton_self _)
      simp only [dot, Finset.sum_singleton] at this
      simp only [w0, if_true, hw]
      field_simp
      linarith
    · simp [w0, hi, hv0 i (by simpa using hi)]
  have hwo : weightOf {1} {e0} = w0 := by
    unfold weightOf
    rw [dif_pos hex]
    exact hex.unique hex.exists.choose_spec hprops
  have hrec : IsRecordSel d {1} {e0} := by
    refine ⟨⟨by simpa using he0, by simp, hex⟩, ?_, ?_, ?_⟩
    · intro i hi; rw [hwo]; simp at hi; simp [w0, hi, hwpos]
    · intro e he
      rw [hwo]
      simp only [dot, Finset.sum_singleton, w0, if_true, hw]
      rw [mul_one_div, div_le_one hpos]
      exact hmax e he
    · intro i hi
      rw [hwo]
      simp at hi; subst hi
      simp only [yvec, lam, nCols, Finset.sum_singleton, hmult, Finset.mem_singleton, if_true, w0]
      push_cast
      linarith
  have hD : Dval d {1} (weightOf {1} {e0}) = 2 / 3 * (1 + w) ^ 2 := by
    rw [hwo]
    simp only [Dval, nCols, Finset.sum_singleton, hmult, w0, if_true]
    push_cast
    field_simp
    ring
  have hmem : Dval d {1} (weightOf {1} {e0}) ∈ records d :=
    mem_records_iff.2 ⟨{1}, hS, Finset.singleton_nonempty _, {e0}, hrec, rfl⟩
  have hXD : 2 / 3 * (1 + 2 * c ^ 2) ^ 2 ≤ 2 / 3 * (1 + w) ^ 2 := by
    have : 1 + 2 * c ^ 2 ≤ 1 + w := by linarith
    have h0 : 0 ≤ 1 + 2 * c ^ 2 := by positivity
    nlinarith
  refine ⟨⟨_, hmem⟩, ?_, ?_⟩
  · calc _ ≤ 2 / 3 * (1 + w) ^ 2 := hXD
      _ = Dval d {1} (weightOf {1} {e0}) := hD.symm
      _ ≤ Lmax d := le_Lmax hmem
  · rw [div_lt_iff₀ hdpos]
    rcases Nat.lt_or_ge d 6 with h6 | h6
    · have hd5 : d = 5 := by omega
      subst hd5
      have hc5 : c = (1 + Real.sqrt 5) / 4 := by
        rw [hcdef]; norm_num [Real.cos_pi_div_five]
      have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hs2 : 2 ≤ Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
      rw [hc5]
      norm_num
      nlinarith
    · have hd6 : (6 : ℝ) ≤ d := by exact_mod_cast h6
      have hcos6 : Real.cos (Real.pi / 6) ≤ c := by
        apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
        exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hd6
      rw [Real.cos_pi_div_six] at hcos6
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hc2 : 3 / 4 ≤ c ^ 2 := by
        have := Real.sqrt_nonneg 3
        nlinarith
      have h5 : 5 / 2 ≤ 1 + 2 * c ^ 2 := by linarith
      have hX : 25 / 6 ≤ 2 / 3 * (1 + 2 * c ^ 2) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right hX hdpos.le
      nlinarith
end QI1
