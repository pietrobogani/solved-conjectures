import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

namespace JohnsonQuantum

open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n r : ℕ}

private lemma sum_erase_insert (s : Fin n → Fin n → E) (hs : ∀ i k, s i k = s k i)
    {a : Fin n} {T : Finset (Fin n)} (ha : a ∉ T) :
    ∑ i ∈ insert a T, ∑ k ∈ (insert a T).erase i, s i k
      = ∑ i ∈ T, ∑ k ∈ T.erase i, s i k + (2 : ℝ) • ∑ t ∈ T, s a t := by
  have h : ∀ i ∈ T, ∑ k ∈ (insert a T).erase i, s i k = s a i + ∑ k ∈ T.erase i, s i k := by
    intro i hi
    have hai : a ≠ i := fun e => ha (e ▸ hi)
    rw [erase_insert_of_ne hai, sum_insert (fun h => ha (mem_of_mem_erase h)), hs i a]
  rw [sum_insert ha, erase_insert ha, sum_congr rfl h, sum_add_distrib, two_smul]
  module

/-- A symmetric array whose off-diagonal sum over every `r`-set vanishes is zero off the
diagonal. -/
private lemma offDiag_eq_zero (hr : 2 ≤ r) (hrn : r + 2 ≤ n)
    (s : Fin n → Fin n → E) (hs : ∀ i k, s i k = s k i)
    (h : ∀ y : Finset (Fin n), y.card = r → ∑ i ∈ y, ∑ k ∈ y.erase i, s i k = 0)
    {i k : Fin n} (hik : i ≠ k) : s i k = 0 := by
  have h2 : ∀ {v : E}, (2 : ℝ) • v = 0 → v = 0 := fun hv =>
    (smul_eq_zero.1 hv).resolve_left two_ne_zero
  have havoid : ∀ (m : ℕ) (A : Finset (Fin n)), m + A.card ≤ n →
      ∃ R : Finset (Fin n), Disjoint R A ∧ R.card = m := by
    intro m A hm
    obtain ⟨R, hR, hc⟩ := exists_subset_card_eq (s := Aᶜ) (n := m)
      (by rw [card_compl, Fintype.card_fin]; omega)
    exact ⟨R, disjoint_of_subset_left hR disjoint_compl_left, hc⟩
  -- the difference of two rows does not depend on the column
  have indep : ∀ i l k t : Fin n, i ≠ l → k ≠ i → k ≠ l → t ≠ i → t ≠ l →
      s i k - s l k = s i t - s l t := by
    intro i l k t hil hki hkl hti htl
    by_cases hkt : k = t
    · rw [hkt]
    have h4 : ({i, l, k, t} : Finset (Fin n)).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hkt]
      · simp [hkl.symm, htl.symm]
      · simp [hil, hki.symm, hti.symm]
    obtain ⟨R, hR, hc⟩ := havoid (r - 2) {i, l, k, t} (by omega)
    simp only [disjoint_insert_right, disjoint_singleton_right] at hR
    obtain ⟨hiR, hlR, hkR, htR⟩ := hR
    have F : ∀ a b : Fin n, a ≠ b → a ∉ R → b ∉ R →
        ∑ x ∈ R, ∑ z ∈ R.erase x, s x z + (2 : ℝ) • ∑ z ∈ R, s b z
          + (2 : ℝ) • (s a b + ∑ z ∈ R, s a z) = 0 := by
      intro a b hab haR hbR
      have ha' : a ∉ insert b R := by simp [hab, haR]
      have := h (insert a (insert b R)) (by
        rw [card_insert_of_notMem ha', card_insert_of_notMem hbR]; omega)
      rwa [sum_erase_insert s hs ha', sum_erase_insert s hs hbR, sum_insert hbR] at this
    have e1 := F i k hki.symm hiR hkR
    have e2 := F l k hkl.symm hlR hkR
    have e3 := F i t hti.symm hiR htR
    have e4 := F l t htl.symm hlR htR
    rw [← sub_eq_zero]
    apply h2
    calc (2 : ℝ) • (s i k - s l k - (s i t - s l t))
        = _ - _ - _ + _ := by
          rw [show (2 : ℝ) • (s i k - s l k - (s i t - s l t))
            = (∑ x ∈ R, ∑ z ∈ R.erase x, s x z + (2 : ℝ) • ∑ z ∈ R, s k z
                + (2 : ℝ) • (s i k + ∑ z ∈ R, s i z))
              - (∑ x ∈ R, ∑ z ∈ R.erase x, s x z + (2 : ℝ) • ∑ z ∈ R, s k z
                + (2 : ℝ) • (s l k + ∑ z ∈ R, s l z))
              - (∑ x ∈ R, ∑ z ∈ R.erase x, s x z + (2 : ℝ) • ∑ z ∈ R, s t z
                + (2 : ℝ) • (s i t + ∑ z ∈ R, s i z))
              + (∑ x ∈ R, ∑ z ∈ R.erase x, s x z + (2 : ℝ) • ∑ z ∈ R, s t z
                + (2 : ℝ) • (s l t + ∑ z ∈ R, s l z)) by module]
      _ = 0 := by rw [e1, e2, e3, e4]; simp
  have step : ∀ i l k : Fin n, i ≠ l → k ≠ i → k ≠ l → s i k = s l k := by
    intro i l k hil hki hkl
    obtain ⟨R, hR, hc⟩ := havoid (r - 1) {i, l} (by rw [card_pair hil]; omega)
    simp only [disjoint_insert_right, disjoint_singleton_right] at hR
    obtain ⟨hiR, hlR⟩ := hR
    have hconst : ∀ t ∈ R, s i t - s l t = s i k - s l k := fun t ht =>
      indep i l t k hil (fun e => hiR (e ▸ ht)) (fun e => hlR (e ▸ ht)) hki hkl
    have F : ∀ a : Fin n, a ∉ R →
        ∑ x ∈ R, ∑ z ∈ R.erase x, s x z + (2 : ℝ) • ∑ z ∈ R, s a z = 0 := by
      intro a ha
      have := h (insert a R) (by rw [card_insert_of_notMem ha]; omega)
      rwa [sum_erase_insert s hs ha] at this
    have e : (2 : ℝ) • (∑ t ∈ R, (s i t - s l t)) = 0 := by
      rw [sum_sub_distrib, smul_sub, sub_eq_zero]
      exact add_left_cancel ((F i hiR).trans (F l hlR).symm)
    have := h2 e
    rw [sum_congr rfl hconst, sum_const, ← Nat.cast_smul_eq_nsmul ℝ] at this
    rw [← sub_eq_zero]
    exact (smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 (by omega))
  have const : ∀ a b : Fin n, a ≠ b → s a b = s i k := by
    intro a b hab
    by_cases ha : i = b
    · subst ha
      rw [hs a i]
      by_cases hak : a = k
      · rw [hak]
      · rw [step i k a hik hab hak, hs k a]
        exact step a i k hab (Ne.symm hak) hik.symm
    · by_cases hai : a = i
      · subst hai
        rw [hs a b, hs a k]
        by_cases hbk : b = k
        · rw [hbk]
        · exact step b k a hbk hab hik
      · rw [step a i b hai hab.symm (Ne.symm ha), hs i b, hs i k]
        by_cases hbk : b = k
        · rw [hbk]
        · exact step b k i hbk ha hik
  obtain ⟨y, -, hy⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := r)
    (by rw [card_univ, Fintype.card_fin]; omega)
  have hsum := h y hy
  have hc : ∀ a ∈ y, ∑ b ∈ y.erase a, s a b = (r - 1) • s i k := by
    intro a ha
    rw [sum_congr rfl fun b hb => const a b (ne_of_mem_erase hb).symm, sum_const,
      card_erase_of_mem ha, hy]
  rw [sum_congr rfl hc, sum_const, hy, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ] at hsum
  exact (smul_eq_zero.1 hsum).resolve_left
    (Nat.cast_ne_zero.2 (mul_ne_zero (by omega) (by omega)))

/-- **C1, C2.** A quadratic form vanishing on every `r`-set. -/
theorem quad_rel {E : Type*} [AddCommGroup E] [Module ℝ E] {n r : ℕ} (hr : 2 ≤ r)
    (hrn : r + 2 ≤ n) (c : Fin n → Fin n → E)
    (h : ∀ y : Finset (Fin n), y.card = r → ∑ i ∈ y, ∑ k ∈ y, c i k = 0)
    {i k : Fin n} (hik : i ≠ k) : ((r : ℝ) - 1) • (c i k + c k i) + c i i + c k k = 0 := by
  have hr1 : (r : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  set s : Fin n → Fin n → E := fun i k =>
    c i k + c k i + ((r : ℝ) - 1)⁻¹ • (c i i + c k k) with hsdef
  have hsum : ∀ y : Finset (Fin n), y.card = r → ∑ i ∈ y, ∑ k ∈ y.erase i, s i k = 0 := by
    intro y hy
    have e : ∀ a ∈ y, ∑ b ∈ y.erase a, s a b = ∑ b ∈ y, s a b - s a a := fun a ha => by
      rw [← sum_erase_add y _ ha, add_sub_cancel_right]
    rw [sum_congr rfl e, sum_sub_distrib]
    have h1 : ∑ a ∈ y, ∑ b ∈ y, c b a = 0 := by rw [sum_comm]; exact h y hy
    have hS : ∑ a ∈ y, ∑ b ∈ y, s a b
        = ((r : ℝ) - 1)⁻¹ • ((2 * r : ℝ) • ∑ a ∈ y, c a a) := by
      simp only [hsdef, sum_add_distrib, ← smul_sum, sum_const, hy, h y hy, h1, zero_add,
        add_zero]
      rw [← Nat.cast_smul_eq_nsmul ℝ]
      module
    have hD : ∑ a ∈ y, s a a
        = (2 : ℝ) • ∑ a ∈ y, c a a + ((r : ℝ) - 1)⁻¹ • ((2 : ℝ) • ∑ a ∈ y, c a a) := by
      simp only [hsdef, sum_add_distrib, ← smul_sum, two_smul]
    rw [hS, hD]
    match_scalars
    field_simp
    ring
  have := offDiag_eq_zero hr hrn s (fun a b => by simp only [hsdef]; module) hsum hik
  have h3 := congrArg (((r : ℝ) - 1) • ·) this
  simp only [hsdef, smul_add, smul_zero, smul_inv_smul₀ hr1] at h3
  rw [smul_add, add_assoc]
  exact h3

end JohnsonQuantum
