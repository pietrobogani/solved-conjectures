import QI1.Fourier
import QI1.Polytope
import QI1.Records
import QI1.SinglePair

/-! # Sharpness (U) -/

open Finset

noncomputable section
open scoped Classical

namespace QI1

variable {d : ℕ} [NeZero d]

lemma yvec_nonneg {S : Finset ℕ} {w : ℕ → ℝ} (hy : ∀ i ∈ S, 0 < yvec d S w i) (i : ℕ) :
    0 ≤ yvec d S w i := by
  by_cases hi : i ∈ S
  · exact (hy i hi).le
  · simp [yvec, hi]

lemma Q_smul (c : ℝ) (f : ℕ → ℝ) : Q d (fun i => c * f i) = c ^ 2 * Q d f := by
  have h1 : tot d (fun i => c * f i) = c * tot d f := by unfold tot; rw [Finset.mul_sum]
  have h2 : ∑ i ∈ orbits d, (c * f i) ^ 2 / (mult d i : ℝ) =
      c ^ 2 * ∑ i ∈ orbits d, f i ^ 2 / (mult d i : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  simp only [Q, h1, h2]; ring

lemma bx_le {S : Finset ℕ} (hS : S ⊆ orbits d) {w : ℕ → ℝ} (hw : ∀ i ∈ S, 0 < w i)
    (hE : ∀ e ∈ E d S, dot S e w ≤ 1) {u : ZMod d → ℝ} (hu0 : ∀ j, 0 ≤ u j) (hu : u ≠ 0)
    (hsupp : ∀ i ∈ orbits d, i ∉ S → xOf d u i = 0) :
    ∑ i ∈ S, (1 + w i) * xOf d u i ≤ 1 := by
  obtain ⟨z, hz, -, hx⟩ := F5 hS hu0 hu hsupp
  have h1 := P3 hS hw hE z hz
  have hEn : 0 ≤ ∑ j ∈ S, evec d S z j := Finset.sum_nonneg fun j _ => evec_nonneg S z j
  have h2 : ∑ i ∈ S, (1 + w i) * xOf d u i = ∑ i ∈ S, (1 + w i) * gen S (evec d S z) i :=
    Finset.sum_congr rfl fun i hi => by rw [hx i (hS hi)]
  have h3 : ∑ i ∈ S, (1 + w i) * gen S (evec d S z) i =
      (∑ j ∈ S, evec d S z j + dot S (evec d S z) w) / (1 + ∑ j ∈ S, evec d S z j) := by
    unfold gen dot
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, h3, div_le_one (by linarith)]
  linarith

/-- U1: for a record `(S, R)` attaining `L` and `x = (1+ε) y / L` with small `ε`, `a(x)` is not
CP (F5, F7 and P3 give `b·x ≤ 1`, against `b·x = 1 + ε`). -/
theorem U_not_cp (hd : 5 ≤ d) {S : Finset ℕ} (hS : S ⊆ orbits d) (hne : S.Nonempty)
    {R : Finset (ℕ → ℝ)} (hR : IsRecordSel d S R) (hD : Dval d S (weightOf S R) = Lmax d)
    {ε : ℝ} (hε : 0 < ε) (hsmall : (1 + ε) ^ 2 / Lmax d < d / (4 * ((d : ℝ) - 1))) :
    ¬ CP (aOf d (fun i => (1 + ε) * yvec d S (weightOf S R) i / Lmax d)) := by
  intro hCP
  obtain ⟨-, hwpos, hEw, hypos⟩ := hR
  have hL : 0 < Lmax d := by
    obtain ⟨-, h2, h3⟩ := R3_records hd
    have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
    have : 0 < 4 * ((d : ℝ) - 1) / d := div_pos (by linarith) (by linarith)
    linarith
  obtain ⟨m, u, μ, hu, hu0, hμ0, hμ1, hx⟩ := F7 hCP
  have hx' : ∀ i ∈ orbits d, (1 + ε) * yvec d S (weightOf S R) i / Lmax d =
      ∑ t, μ t * xOf d (u t) i := fun i hi => hx i hi
  have hvan : ∀ t, 0 < μ t → ∀ i ∈ orbits d, i ∉ S → xOf d (u t) i = 0 := by
    intro t ht i hi hiS
    have h0 : ∑ t, μ t * xOf d (u t) i = 0 := by
      rw [← hx' i hi]; simp [yvec, hiS]
    have := (Finset.sum_eq_zero_iff_of_nonneg
      (fun t _ => mul_nonneg (hμ0 t) (F4_nonneg _ _))).mp h0 t (Finset.mem_univ t)
    exact (mul_eq_zero.mp this).resolve_left ht.ne'
  have hbx : ∑ i ∈ S, (1 + weightOf S R i) * ((1 + ε) * yvec d S (weightOf S R) i / Lmax d) ≤ 1 := by
    calc ∑ i ∈ S, (1 + weightOf S R i) * ((1 + ε) * yvec d S (weightOf S R) i / Lmax d)
        = ∑ i ∈ S, (1 + weightOf S R i) * ∑ t, μ t * xOf d (u t) i :=
          Finset.sum_congr rfl fun i hi => by rw [hx' i (hS hi)]
      _ = ∑ t, μ t * ∑ i ∈ S, (1 + weightOf S R i) * xOf d (u t) i := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ t, μ t * 1 := by
          refine Finset.sum_le_sum fun t _ => ?_
          rcases (hμ0 t).eq_or_lt with h | h
          · rw [← h]; simp
          · exact mul_le_mul_of_nonneg_left
              (bx_le hS hwpos hEw (hu0 t) (hu t) (hvan t h)) (hμ0 t)
      _ = 1 := by simp [hμ1]
  have heq : ∑ i ∈ S, (1 + weightOf S R i) * ((1 + ε) * yvec d S (weightOf S R) i / Lmax d) =
      1 + ε := by
    have h1 := (R1_Q hS (weightOf S R)).2
    rw [hD] at h1
    calc _ = (1 + ε) / Lmax d * ∑ i ∈ S, (1 + weightOf S R i) * yvec d S (weightOf S R) i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 1 + ε := by rw [h1]; field_simp
  linarith

/-- U: sharpness of `ρ_d`: for every `s > ρ_d` there is a DNN, non-CP `a` with `a_0 = 1` and
`sqDistance a ≤ s²`. -/
theorem U_sharp (hd : 5 ≤ d) {s : ℝ} (hs : rho d < s) :
    ∃ a : ZMod d → ℝ, a 0 = 1 ∧ DNN a ∧ sqDistance a ≤ s ^ 2 ∧ ¬ CP a := by
  obtain ⟨hne, h2, h3⟩ := R3_records hd
  have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hLd : 4 * ((d : ℝ) - 1) / d < Lmax d := by linarith
  have hL : 0 < Lmax d := lt_trans (div_pos (by linarith) hdpos) hLd
  obtain ⟨S, hS, hSne, R, hR, hD⟩ := mem_records_iff.mp (Lmax_mem hne)
  unfold rho at hs
  rw [dif_neg (NeZero.ne d)] at hs
  have hs0 : 0 < s := lt_of_le_of_lt (Real.sqrt_nonneg _) hs
  have hs2 : (d : ℝ) / Lmax d < s ^ 2 := (Real.sqrt_lt' hs0).mp hs
  have c1 : 1 / Lmax d < s ^ 2 / d := by
    rw [lt_div_iff₀ hdpos]
    calc 1 / Lmax d * d = d / Lmax d := by ring
      _ < s ^ 2 := hs2
  have c2 : 1 / Lmax d < d / (4 * ((d : ℝ) - 1)) := by
    rw [div_lt_div_iff₀ hL (by linarith)]
    have := (div_lt_iff₀ hdpos).mp hLd
    linarith
  obtain ⟨c, hc⟩ : ∃ c, c = min (s ^ 2 / d) (d / (4 * ((d : ℝ) - 1))) := ⟨_, rfl⟩
  have hc1 : 1 / Lmax d < c := by rw [hc]; exact lt_min c1 c2
  have hcs : c ≤ s ^ 2 / d := by rw [hc]; exact min_le_left _ _
  have hcd : c ≤ d / (4 * ((d : ℝ) - 1)) := by rw [hc]; exact min_le_right _ _
  have hcL : 1 < c * Lmax d := by
    have := (div_lt_iff₀ hL).mp hc1
    linarith
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (c * Lmax d) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have hr2 : r ^ 2 = c * Lmax d := by rw [hr]; exact Real.sq_sqrt (by linarith)
  have hr1 : 1 < r := by nlinarith
  have hε : 0 < (r - 1) / 2 := by linarith
  have hsm : (1 + (r - 1) / 2) ^ 2 / Lmax d < c := by
    rw [div_lt_iff₀ hL]; nlinarith
  set ε := (r - 1) / 2 with hεdef
  have hsmall : (1 + ε) ^ 2 / Lmax d < d / (4 * ((d : ℝ) - 1)) := lt_of_lt_of_le hsm hcd
  have hRe := hR
  have hD' : Dval d S (weightOf S R) = Lmax d := hD.symm
  have hncp := U_not_cp hd hS hSne hR hD' hε hsmall
  have hy := hR.2.2.2
  have hxnn : ∀ i, 0 ≤ (1 + ε) * yvec d S (weightOf S R) i / Lmax d := fun i =>
    div_nonneg (mul_nonneg (by linarith) (yvec_nonneg hy i)) hL.le
  have hQ : Q d (fun i => (1 + ε) * yvec d S (weightOf S R) i / Lmax d) = (1 + ε) ^ 2 / Lmax d := by
    have e : (fun i => (1 + ε) * yvec d S (weightOf S R) i / Lmax d) =
        fun i => ((1 + ε) / Lmax d) * yvec d S (weightOf S R) i := by
      funext i; ring
    rw [e, Q_smul, (R1_Q hS (weightOf S R)).1, hD']
    field_simp
  have htot := R4_tot_lt (by omega) (fun i _ => hxnn i) (hQ ▸ hsmall)
  refine ⟨aOf d (fun i => (1 + ε) * yvec d S (weightOf S R) i / Lmax d), F1_zero _,
    F3 (fun i _ => hxnn i) htot.le, ?_, hncp⟩
  rw [F1_sqDistance, hQ]
  have : (1 + ε) ^ 2 / Lmax d ≤ s ^ 2 / d := lt_of_lt_of_le hsm hcs |>.le
  rw [le_div_iff₀ hdpos] at this
  calc (d : ℝ) * ((1 + ε) ^ 2 / Lmax d) = (1 + ε) ^ 2 / Lmax d * d := by ring
    _ ≤ s ^ 2 := this

end QI1
