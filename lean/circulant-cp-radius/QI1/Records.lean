import QI1.Formula
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Record algebra (R1, R2, R4) and facts about `records`, `Lmax` -/

open Finset

set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QI1

variable {d : ℕ} [NeZero d]

/-- Membership in `records`: unfolding of the definition (step 3). -/
theorem mem_records_iff {D : ℝ} :
    D ∈ records d ↔ ∃ S ⊆ orbits d, S.Nonempty ∧ ∃ R, IsRecordSel d S R ∧
      D = Dval d S (weightOf S R) := by
  simp only [records, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
    Finset.mem_image]
  constructor
  · rintro ⟨S, ⟨hS, hne⟩, R, ⟨-, hR⟩, rfl⟩
    exact ⟨S, hS, hne, R, hR, rfl⟩
  · rintro ⟨S, hS, hne, R, hR, rfl⟩
    exact ⟨S, ⟨hS, hne⟩, R, ⟨hR.1.1, hR⟩, rfl⟩

/-- Every record is at most `Lmax`. -/
theorem le_Lmax {D : ℝ} (hD : D ∈ records d) : D ≤ Lmax d := by
  have h : (records d).Nonempty := ⟨D, hD⟩
  rw [Lmax, dif_pos h]
  exact Finset.le_max' _ _ hD

/-- If there is a record, `Lmax` is one. -/
theorem Lmax_mem (h : (records d).Nonempty) : Lmax d ∈ records d := by
  rw [Lmax, dif_pos h]
  exact Finset.max'_mem _ _

theorem mult_pos (d i : ℕ) : (0 : ℝ) < (mult d i : ℝ) := by
  unfold mult; split_ifs <;> norm_num

theorem nCols_cast (S : Finset ℕ) : (nCols d S : ℝ) = ∑ i ∈ S, (mult d i : ℝ) := by
  simp [nCols]

theorem lam_mul (S : Finset ℕ) (w : ℕ → ℝ) :
    lam d S w * (1 + nCols d S) = ∑ i ∈ S, (mult d i : ℝ) * (1 + w i) := by
  have : (0 : ℝ) < 1 + nCols d S := by positivity
  unfold lam; field_simp

theorem sum_yvec (S : Finset ℕ) (w : ℕ → ℝ) : ∑ j ∈ S, yvec d S w j = lam d S w := by
  have h1 : ∑ j ∈ S, yvec d S w j = ∑ j ∈ S, ((mult d j : ℝ) * (1 + w j) - (mult d j : ℝ) * lam d S w) :=
    Finset.sum_congr rfl (fun j hj => by simp [yvec, hj]; ring)
  rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← nCols_cast]
  have := lam_mul (d := d) S w
  linarith

theorem yvec_div (S : Finset ℕ) (w : ℕ → ℝ) {i : ℕ} (hi : i ∈ S) :
    yvec d S w i / (mult d i : ℝ) = 1 + w i - lam d S w := by
  have := (mult_pos d i).ne'
  simp [yvec, hi]; field_simp

theorem tot_yvec {S : Finset ℕ} (hS : S ⊆ orbits d) (w : ℕ → ℝ) :
    tot d (yvec d S w) = lam d S w := by
  rw [← sum_yvec S w, tot]
  exact (Finset.sum_subset hS (fun i _ hi => by simp [yvec, hi])).symm

/-- R1a: `M_S y = b` on `S`, i.e. `∑_{j ∈ S} y_j + y_i / m_i = b_i`, for arbitrary `b = 1 + w`
and `y`, `λ` computed from `b`. -/
theorem R1_eq {S : Finset ℕ} (_hS : S ⊆ orbits d) (w : ℕ → ℝ) {i : ℕ} (hi : i ∈ S) :
    ∑ j ∈ S, yvec d S w j + yvec d S w i / (mult d i : ℝ) = 1 + w i := by
  rw [sum_yvec, yvec_div S w hi]; ring

/-- R1b: `Q(y) = D` (and `b · y = D`) for arbitrary `b = 1 + w`. -/
theorem R1_Q {S : Finset ℕ} (hS : S ⊆ orbits d) (w : ℕ → ℝ) :
    Q d (yvec d S w) = Dval d S w ∧ ∑ i ∈ S, (1 + w i) * yvec d S w i = Dval d S w := by
  have hn : (0 : ℝ) < 1 + nCols d S := by positivity
  have hB := lam_mul (d := d) S w
  have hD : Dval d S w = ∑ i ∈ S, (mult d i : ℝ) * (1 + w i) ^ 2 -
      lam d S w * ∑ i ∈ S, (mult d i : ℝ) * (1 + w i) := by
    unfold Dval
    rw [← hB]; field_simp
  have hsq : ∑ i ∈ orbits d, yvec d S w i ^ 2 / (mult d i : ℝ) =
      ∑ i ∈ S, (mult d i : ℝ) * (1 + w i - lam d S w) ^ 2 := by
    rw [← Finset.sum_subset hS (fun i _ hi => by simp [yvec, hi])]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have := (mult_pos d i).ne'
    simp only [yvec, hi, if_true]; field_simp
  have e1 : ∑ i ∈ S, (mult d i : ℝ) * (1 + w i - lam d S w) ^ 2 =
      ∑ i ∈ S, (mult d i : ℝ) * (1 + w i) ^ 2 - 2 * lam d S w * ∑ i ∈ S, (mult d i : ℝ) * (1 + w i)
        + lam d S w ^ 2 * ∑ i ∈ S, (mult d i : ℝ) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  constructor
  · rw [Q, tot_yvec hS, hsq, e1, hD]
    rw [nCols_cast] at hB
    linear_combination lam d S w * hB
  · have : ∑ i ∈ S, (1 + w i) * yvec d S w i =
        ∑ i ∈ S, ((mult d i : ℝ) * (1 + w i) ^ 2 - (mult d i : ℝ) * (1 + w i) * lam d S w) :=
      Finset.sum_congr rfl (fun i hi => by simp [yvec, hi]; ring)
    rw [this, Finset.sum_sub_distrib, ← Finset.sum_mul, hD]; ring

theorem Q_div (d : ℕ) (x : ℕ → ℝ) (q : ℝ) : Q d (fun i => x i / q) = Q d x / q ^ 2 := by
  have h1 : ∑ i ∈ orbits d, x i / q = (∑ i ∈ orbits d, x i) / q := (Finset.sum_div _ _ _).symm
  have h2 : ∑ i ∈ orbits d, (x i / q) ^ 2 / (mult d i : ℝ) =
      (∑ i ∈ orbits d, x i ^ 2 / (mult d i : ℝ)) / q ^ 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun i _ => by ring)
  simp only [Q, tot, h1, h2]
  ring

/-- R2: if `x > 0` on `S` is supported on `S` with `M_S x = Q(x) c` on `S`, then `y` computed from
`b = c` is `x / Q(x)` and `D = 1 / Q(x)`. -/
theorem R2 {S : Finset ℕ} (hS : S ⊆ orbits d) (hne : S.Nonempty) {x c : ℕ → ℝ}
    (hxpos : ∀ i ∈ S, 0 < x i) (hxsupp : ∀ i, i ∉ S → x i = 0)
    (hM : ∀ i ∈ S, ∑ j ∈ S, x j + x i / (mult d i : ℝ) = Q d x * c i) :
    (∀ i ∈ S, yvec d S (fun i => c i - 1) i = x i / Q d x) ∧
      Dval d S (fun i => c i - 1) = 1 / Q d x := by
  set T := ∑ j ∈ S, x j with hT
  have hTpos : 0 < T := Finset.sum_pos hxpos hne
  have htot : tot d x = T := by
    rw [tot]; exact (Finset.sum_subset hS (fun i _ hi => by simp [hxsupp i hi])).symm
  have hq : Q d x = T ^ 2 + ∑ i ∈ S, x i ^ 2 / (mult d i : ℝ) := by
    rw [Q, htot]
    congr 1
    exact (Finset.sum_subset hS (fun i _ hi => by simp [hxsupp i hi])).symm
  have hqpos : 0 < Q d x := by
    rw [hq]
    have : 0 ≤ ∑ i ∈ S, x i ^ 2 / (mult d i : ℝ) :=
      Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (mult_pos d i).le)
    positivity
  have hc : ∀ i ∈ S, c i = (T + x i / (mult d i : ℝ)) / Q d x := fun i hi => by
    rw [eq_div_iff hqpos.ne']; linarith [hM i hi]
  have hlam : lam d S (fun i => c i - 1) = T / Q d x := by
    have h1 := lam_mul (d := d) S (fun i => c i - 1)
    have h2 : ∑ i ∈ S, (mult d i : ℝ) * (1 + (c i - 1)) = (T * ∑ i ∈ S, (mult d i : ℝ) + T) / Q d x := by
      have : ∑ i ∈ S, (mult d i : ℝ) * (1 + (c i - 1)) =
          ∑ i ∈ S, ((mult d i : ℝ) * T + x i) / Q d x := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have := (mult_pos d i).ne'
        rw [show 1 + (c i - 1) = c i by ring, hc i hi]; field_simp
      rw [this, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, hT]; ring_nf
    rw [h2, nCols_cast] at h1
    have : (0 : ℝ) < 1 + ∑ i ∈ S, (mult d i : ℝ) := by
      have : 0 ≤ ∑ i ∈ S, (mult d i : ℝ) := Finset.sum_nonneg (fun i _ => (mult_pos d i).le)
      linarith
    field_simp at h1 ⊢
    nlinarith [h1]
  have hy : yvec d S (fun i => c i - 1) = fun i => x i / Q d x := by
    funext i
    by_cases hi : i ∈ S
    · have := (mult_pos d i).ne'
      simp only [yvec, hi, if_true, hlam, hc i hi]
      field_simp; ring
    · simp [yvec, hi, hxsupp i hi]
  refine ⟨fun i hi => by rw [hy], ?_⟩
  rw [← (R1_Q hS (fun i => c i - 1)).1, hy]
  have : Q d (fun i => x i / Q d x) = Q d x / Q d x ^ 2 := Q_div d x (Q d x)
  rw [this]; field_simp

theorem sum_mult (d : ℕ) [NeZero d] : ∑ i ∈ orbits d, (mult d i : ℝ) = d - 1 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' d
  · obtain _ | m := k
    · have := NeZero.ne (2 * 0); simp at this
    have h : orbits (2 * (m + 1)) = Finset.Icc 1 (m + 1) := by
      simp [orbits]
    rw [h, Finset.sum_Icc_succ_top (by omega)]
    have h2 : ∑ i ∈ Finset.Icc 1 m, (mult (2 * (m + 1)) i : ℝ) = ∑ i ∈ Finset.Icc 1 m, (2 : ℝ) :=
      Finset.sum_congr rfl (fun i hi => by
        have : ¬ 2 * i = 2 * (m + 1) := by simp at hi; omega
        simp [mult, this])
    rw [h2]
    simp [mult]; ring
  · have h : orbits (2 * k + 1) = Finset.Icc 1 k := by
      simp [orbits]; congr 1; omega
    rw [h]
    have h2 : ∑ i ∈ Finset.Icc 1 k, (mult (2 * k + 1) i : ℝ) = ∑ i ∈ Finset.Icc 1 k, (2 : ℝ) :=
      Finset.sum_congr rfl (fun i hi => by
        have : ¬ 2 * i = 2 * k + 1 := by omega
        simp [mult, this])
    rw [h2]; simp; ring

/-- R4a: `Q(x) ≥ t² d / (d - 1)` for `x ≥ 0` (`d ≥ 2`). -/
theorem R4_lower (hd : 2 ≤ d) {x : ℕ → ℝ} (_hx : ∀ i ∈ orbits d, 0 ≤ x i) :
    tot d x ^ 2 * d / (d - 1) ≤ Q d x := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  have h := Finset.sq_sum_div_le_sum_sq_div (orbits d) x (g := fun i => (mult d i : ℝ))
    (fun i _ => mult_pos d i)
  rw [sum_mult] at h
  rw [Q]
  have e : tot d x ^ 2 * d / (d - 1) = tot d x ^ 2 + tot d x ^ 2 / (d - 1) := by
    have : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
    field_simp; ring
  rw [e]
  have : tot d x ^ 2 / (d - 1) ≤ ∑ i ∈ orbits d, x i ^ 2 / (mult d i : ℝ) := h
  linarith

/-- R4b: `Q(x) < d / (4 (d - 1))` forces `t < 1/2`. -/
theorem R4_tot_lt (hd : 2 ≤ d) {x : ℕ → ℝ} (hx : ∀ i ∈ orbits d, 0 ≤ x i)
    (hQ : Q d x < d / (4 * (d - 1))) : tot d x < 1 / 2 := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  have h := R4_lower hd hx
  have ht0 : 0 ≤ tot d x := Finset.sum_nonneg hx
  have h2 : tot d x ^ 2 * d / (d - 1) < d / (4 * (d - 1)) := lt_of_le_of_lt h hQ
  have hpos : (0 : ℝ) < d - 1 := by linarith
  rw [div_lt_div_iff₀ hpos (by positivity)] at h2
  by_contra hcon
  have hcon := not_lt.mp hcon
  have ht2 : 1 / 4 ≤ tot d x ^ 2 := by nlinarith
  have hp : 0 < (d : ℝ) * (d - 1) := mul_pos (by linarith) hpos
  nlinarith [mul_le_mul_of_nonneg_right ht2 hp.le]

/-- R4c: `Q(x) ≤ 2 t²` for `x ≥ 0`. -/
theorem R4_upper {x : ℕ → ℝ} (hx : ∀ i ∈ orbits d, 0 ≤ x i) : Q d x ≤ 2 * tot d x ^ 2 := by
  have h1 : ∑ i ∈ orbits d, x i ^ 2 / (mult d i : ℝ) ≤ ∑ i ∈ orbits d, x i * tot d x := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hle : x i ≤ tot d x := Finset.single_le_sum (f := x) hx hi
    have hm : (1 : ℝ) ≤ (mult d i : ℝ) := by unfold mult; split_ifs <;> norm_num
    calc x i ^ 2 / (mult d i : ℝ) ≤ x i ^ 2 := div_le_self (sq_nonneg _) hm
      _ = x i * x i := by ring
      _ ≤ x i * tot d x := mul_le_mul_of_nonneg_left hle (hx i hi)
  rw [← Finset.sum_mul] at h1
  have : ∑ i ∈ orbits d, x i = tot d x := rfl
  rw [this] at h1
  rw [Q]; nlinarith [h1]

end QI1
