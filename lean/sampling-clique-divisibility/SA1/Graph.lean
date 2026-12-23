import SA1.Layers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SA1

namespace Graph

private def digit (r x : ℕ) : ZMod 1800 :=
  ((2 * x + r : ℕ) : ZMod 1800)

private theorem digit_val {r x : ℕ} (hr : r < 2) (hx : x < 900) :
    (digit r x).val = 2 * x + r := by
  have h : 2 * x + r < 1800 := by omega
  unfold digit
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]

private theorem mem_digit_image (P : ℕ → Prop) [DecidablePred P]
    (r : ℕ) (hr : r < 2) (a : ZMod 1800) :
    a ∈ ((Finset.range 900).filter P).image (digit r) ↔
      a.val % 2 = r ∧ P (a.val / 2) := by
  constructor
  · intro ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hx, hp⟩ := Finset.mem_filter.mp hx
    rw [digit_val hr (Finset.mem_range.mp hx)]
    have hdiv : (2 * x + r) / 2 = x := by omega
    exact ⟨by omega, by simpa only [hdiv] using hp⟩
  · rintro ⟨ha, hp⟩
    have hv : a.val < 1800 := ZMod.val_lt a
    have hx : a.val / 2 < 900 := by omega
    refine Finset.mem_image.mpr
      ⟨a.val / 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, hp⟩, ?_⟩
    have he : (digit r (a.val / 2)).val = a.val := by
      rw [digit_val hr hx]
      omega
    simpa only [ZMod.natCast_zmod_val] using
      congrArg (fun n : ℕ => (n : ZMod 1800)) he

private theorem char_nat_mul (n : ℕ) (t : ZMod 1800) :
    ZMod.stdAddChar ((n : ZMod 1800) * t) = ζ ^ (n * t.val) := by
  have hpow (m : ℕ) : ZMod.stdAddChar (m : ZMod 1800) = ζ ^ m := by
    have hm : (m : ZMod 1800) = m • (1 : ZMod 1800) := by
      rw [nsmul_eq_mul, mul_one]
    change ZMod.stdAddChar (m : ZMod 1800) =
      (ZMod.stdAddChar (1 : ZMod 1800)) ^ m
    rw [hm, AddChar.map_nsmul_eq_pow]
  calc
    ZMod.stdAddChar ((n : ZMod 1800) * t) =
        ZMod.stdAddChar ((n * t.val : ℕ) : ZMod 1800) := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    _ = ζ ^ (n * t.val) := hpow _

private theorem sum_digit_image (P : ℕ → Prop) [DecidablePred P]
    (r : ℕ) (hr : r < 2) (t : ZMod 1800) :
    (∑ a ∈ ((Finset.range 900).filter P).image (digit r),
      ZMod.stdAddChar (a * t)) =
    ∑ x ∈ (Finset.range 900).filter P, ζ ^ ((2 * x + r) * t.val) := by
  have hinj : ∀ x ∈ (Finset.range 900).filter P,
      ∀ y ∈ (Finset.range 900).filter P, digit r x = digit r y → x = y := by
    intro x hx y hy hxy
    have h := congrArg (fun a : ZMod 1800 => a.val) hxy
    rw [digit_val hr (Finset.mem_range.mp (Finset.mem_filter.mp hx).1),
        digit_val hr (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)] at h
    omega
  rw [Finset.sum_image hinj]
  exact Finset.sum_congr rfl (fun x _ => char_nat_mul (2 * x + r) t)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cardF : ((Finset.range 900).filter InF).card = 30 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cardE : ((Finset.range 900).filter InE).card = 30 := by
  decide +kernel

private theorem sum_of_dvd (S : Finset ℕ) (a : ℕ) (h : 1800 ∣ 2 * a) :
    (∑ x ∈ S, ζ ^ (2 * x * a)) = (S.card : ℂ) := by
  calc
    (∑ x ∈ S, ζ ^ (2 * x * a)) = ∑ _x ∈ S, (1 : ℂ) := by
      apply Finset.sum_congr rfl
      intro x _
      apply (isPrimitiveRoot_ζ.pow_eq_one_iff_dvd _).mpr
      obtain ⟨k, hk⟩ := h
      refine ⟨k * x, ?_⟩
      calc
        2 * x * a = (2 * a) * x := by ring
        _ = 1800 * (k * x) := by rw [hk, Nat.mul_assoc]
    _ = (S.card : ℂ) := by simp

private theorem sums_at (a : ℕ) (h : 1800 ∣ 2 * a) :
    sumF a = 30 ∧ sumE a = 30 := by
  constructor
  · unfold sumF
    rw [sum_of_dvd _ a h, cardF] <;> norm_num
  · unfold sumE
    rw [sum_of_dvd _ a h, cardE] <;> norm_num

private theorem zeta_pow_900 : ζ ^ 900 = -1 := by
  have hsq : (ζ ^ 900) ^ 2 = 1 := by
    rw [← pow_mul]
    exact isPrimitiveRoot_ζ.pow_eq_one
  have hne : ζ ^ 900 ≠ 1 := by
    intro h
    exact (by decide : ¬ (1800 : ℕ) ∣ 900)
      ((isPrimitiveRoot_ζ.pow_eq_one_iff_dvd 900).mp h)
  have hprod : (ζ ^ 900 - 1) * (ζ ^ 900 + 1) = 0 := by
    calc
      _ = (ζ ^ 900) ^ 2 - 1 := by ring
      _ = 0 := by rw [hsq, sub_self]
  have hadd : ζ ^ 900 + 1 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne)
  calc
    ζ ^ 900 = (ζ ^ 900 + 1) - 1 := by ring
    _ = -1 := by rw [hadd, zero_sub]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem val_cases :
    ∀ a : Fin 1800, a.val = 0 ∨ a.val = 900 ∨ ZeroF a.val ∨ ZeroE a.val := by
  decide +kernel

end Graph

theorem idem_mask_eq (t : ZMod 1800) :
    idem mask t = (1800 : ℂ)⁻¹ * (sumF t.val + ζ ^ t.val * sumE t.val) := by
  have hmask : mask =
      (((Finset.range 900).filter InF).image (Graph.digit 0)) ∪
      (((Finset.range 900).filter InE).image (Graph.digit 1)) := by
    ext a
    simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Graph.mem_digit_image InF 0 (by decide) a,
      Graph.mem_digit_image InE 1 (by decide) a]
  have hd : Disjoint
      (((Finset.range 900).filter InF).image (Graph.digit 0))
      (((Finset.range 900).filter InE).image (Graph.digit 1)) := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    have h₀ := ((Graph.mem_digit_image InF 0 (by decide) a).mp ha).1
    have h₁ := ((Graph.mem_digit_image InE 1 (by decide) a).mp hb).1
    omega
  unfold idem
  rw [hmask, Finset.sum_union hd, Graph.sum_digit_image InF 0 (by decide) t,
    Graph.sum_digit_image InE 1 (by decide) t]
  simp only [Nat.add_zero]
  apply congrArg (fun z : ℂ => (1800 : ℂ)⁻¹ * (sumF t.val + z))
  rw [sumE, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [show (2 * x + 1) * t.val = t.val + 2 * x * t.val by ring, pow_add]

theorem idem_mask_eq_zero_iff (t : ZMod 1800) :
    idem mask t = 0 ↔ t.val = 900 ∨ (ZeroF t.val ∧ ZeroE t.val) := by
  have hn : (1800 : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by norm_num)
  rw [idem_mask_eq, mul_eq_zero, or_iff_right hn]
  by_cases h900 : t.val = 900
  · rw [h900]
    obtain ⟨hF, hE⟩ := Graph.sums_at 900 (by decide)
    norm_num [hF, hE, Graph.zeta_pow_900]
  by_cases h0 : t.val = 0
  · rw [h0]
    obtain ⟨hF, hE⟩ := Graph.sums_at 0 (by decide)
    have hF0 : ¬ ZeroF 0 := by decide
    norm_num [hF, hE, hF0]
  have hz : ZeroF t.val ∨ ZeroE t.val := by
    rcases Graph.val_cases ⟨t.val, ZMod.val_lt t⟩ with h | h | h
    · exact (h0 h).elim
    · exact (h900 h).elim
    · exact h
  rw [or_iff_right h900, ← sumF_eq_zero_iff, ← sumE_eq_zero_iff]
  rcases hz with hF | hE
  · have hF' := (sumF_eq_zero_iff t.val).mpr hF
    have hp : ζ ^ t.val ≠ 0 := pow_ne_zero _ (isPrimitiveRoot_ζ.ne_zero (by decide))
    simp [hF', mul_eq_zero, hp]
  · have hE' := (sumE_eq_zero_iff t.val).mpr hE
    simp [hE']

end SA1
