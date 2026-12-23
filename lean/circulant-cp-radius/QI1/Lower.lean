import QI1.Fourier
import QI1.Polytope
import QI1.Records
import QI1.SinglePair
import QI1.LowerTan2

set_option linter.unusedSectionVars false

open Finset
noncomputable section
open scoped Classical
namespace QI1
variable {d : ℕ} [NeZero d]

/-- `rho d = √(d / L)` for `d ≠ 0`. -/
theorem rho_eq (d : ℕ) [NeZero d] : rho d = Real.sqrt (d / Lmax d) := by
  simp [rho, NeZero.ne d]

theorem c_bound {i : ℕ} (hi : i ∈ orbits d) :
    ∃ b : ℝ, ∀ (S : Finset ℕ) (c : ℕ → ℝ), i ∈ S → CS d S c → c i ≤ b := by
  obtain ⟨e, he⟩ := P5_axis_nonempty hi
  have hepos := P5_axis_pos hi he
  have hg : gen {i} e ∈ gens d :=
    ⟨{i}, Finset.singleton_subset_iff.2 hi, Finset.singleton_nonempty i, e, he, rfl⟩
  have hgi : gen {i} e i = e i / (1 + e i) := by simp [gen]
  have hgpos : 0 < gen {i} e i := by rw [hgi]; positivity
  refine ⟨1 / gen {i} e i, fun S c hiS hCS => ?_⟩
  have hsupp : ∀ j ∉ S, gen {i} e j = 0 := fun j hj =>
    gen_supp he j (fun h => hj (by rw [Finset.mem_singleton.1 h]; exact hiS))
  have h1 := hCS _ hg hsupp
  have hdot : dot S c (gen {i} e) = c i * gen {i} e i := by
    unfold dot
    rw [Finset.sum_eq_single i]
    · intro j _ hne; simp [gen_supp he j (by simpa using hne)]
    · intro h; exact absurd hiS h
  rw [hdot] at h1
  rw [le_div_iff₀ hgpos]; exact h1

/-- The weight vector `w = c - 1` on `S` (zero off `S`). -/
def wOf (S : Finset ℕ) (c : ℕ → ℝ) : ℕ → ℝ := fun i => if i ∈ S then c i - 1 else 0

theorem dot_comm (S : Finset ℕ) (a b : ℕ → ℝ) : dot S a b = dot S b a :=
  Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem dot_wOf (S : Finset ℕ) (c e : ℕ → ℝ) : dot S e (wOf S c) = dot S c e - ∑ j ∈ S, e j := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i hi => by simp [wOf, hi]; ring)

theorem dot_gen (S S' : Finset ℕ) (c e : ℕ → ℝ) :
    dot S c (gen S' e) = dot S c e / (1 + ∑ j ∈ S', e j) := by
  unfold dot gen
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- A8a: `w · e ≤ 1` on `E_S`. -/
theorem rows_le {S : Finset ℕ} (hSO : S ⊆ orbits d) (hne : S.Nonempty) {c : ℕ → ℝ}
    (hCS : CS d S c) {e : ℕ → ℝ} (he : e ∈ E d S) : dot S e (wOf S c) ≤ 1 := by
  have hg : gen S e ∈ gens d := ⟨S, hSO, hne, e, he, rfl⟩
  have h1 := hCS _ hg (gen_supp he)
  rw [dot_gen] at h1
  have hpos : 0 < 1 + ∑ j ∈ S, e j := by
    have : 0 ≤ ∑ j ∈ S, e j := Finset.sum_nonneg (fun j _ => E_nonneg he j)
    linarith
  rw [div_le_one hpos] at h1
  rw [dot_wOf]; linarith

/-- A8b: a tight generator is the generator of a row of `E_S` with `w · e = 1`. -/
theorem tight_row {S : Finset ℕ} (hSO : S ⊆ orbits d) (_hne : S.Nonempty) {c : ℕ → ℝ}
    (hc1 : ∀ i ∈ S, 1 < c i) (hE : ∀ e ∈ E d S, dot S e (wOf S c) ≤ 1) {g : ℕ → ℝ}
    (hg : g ∈ gens d) (hgs : ∀ i ∉ S, g i = 0) (hg1 : dot S c g = 1) :
    ∃ e ∈ E d S, g = gen S e ∧ dot S e (wOf S c) = 1 := by
  obtain ⟨S', hS'O, hS'ne, e', he', rfl⟩ := hg
  have hσ0 : 0 ≤ ∑ j ∈ S', e' j := Finset.sum_nonneg (fun j _ => E_nonneg he' j)
  have hvanS : ∀ j ∉ S, e' j = 0 := by
    intro j hj
    have := hgs j hj
    simp only [gen] at this
    exact (div_eq_zero_iff.1 this).resolve_right (by linarith)
  have hsum : ∑ j ∈ S', e' j = ∑ j ∈ S, e' j := by
    rw [Finset.sum_subset hS'O (fun j _ hj => E_supp he' j hj),
      Finset.sum_subset hSO (fun j _ hj => hvanS j hj)]
  obtain ⟨z', hz', hez⟩ := E_subset_evec he'
  obtain ⟨hz, -, hev⟩ := P5_restrict hSO hS'O hz' (fun i hi => by rw [← hez]; exact hvanS i hi)
  have hev' : evec d S (fun i => if i ∈ S then z' i else 0) = e' := by rw [hev, ← hez]
  have hwpos : ∀ i ∈ S, 0 < wOf S c i := fun i hi => by
    simp only [wOf, hi, if_true]; linarith [hc1 i hi]
  have hdot : dot S c e' = 1 + ∑ j ∈ S, e' j := by
    rw [dot_gen, hsum] at hg1
    have : 0 < 1 + ∑ j ∈ S, e' j := by
      have : 0 ≤ ∑ j ∈ S, e' j := Finset.sum_nonneg (fun j _ => E_nonneg he' j)
      linarith
    rw [div_eq_one_iff_eq this.ne'] at hg1
    exact hg1
  have h1 : dot S (evec d S (fun i => if i ∈ S then z' i else 0)) (wOf S c) = 1 := by
    rw [hev', dot_wOf, hdot]; ring
  have hmem := P4 hSO hwpos hE hz h1
  rw [hev'] at hmem
  refine ⟨e', hmem, ?_, by rw [dot_wOf, hdot]; ring⟩
  funext j; simp [gen, hsum]

theorem rows_span {S : Finset ℕ} (hSO : S ⊆ orbits d) (hne : S.Nonempty) {m : ℝ} (hm : IsMinQ d m)
    {x c : ℕ → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hxs : ∀ i ∉ S, x i = 0) (hxpos : ∀ i ∈ S, 0 < x i)
    (hQ : Q d x = m) (hCS : CS d S c) (hdot : dot S c x = 1) (hc1 : ∀ i ∈ S, 1 < c i)
    {δ : ℕ → ℝ} (hδs : ∀ i ∉ S, δ i = 0)
    (horth : ∀ e ∈ E d S, dot S e (wOf S c) = 1 → dot S e δ = 0) : ∀ i, δ i = 0 := by
  have hE : ∀ e ∈ E d S, dot S e (wOf S c) ≤ 1 := fun e he => rows_le hSO hne hCS he
  refine spanning hm hSO hx0 hxs hxpos hQ hCS hdot hδs (fun g hg hgs hg1 => ?_)
  obtain ⟨e, he, rfl, hew⟩ := tight_row hSO hne hc1 hE hg hgs hg1
  rw [dot_gen, dot_comm, horth e he hew]; simp

theorem weightOf_eq {S : Finset ℕ} {R : Finset (ℕ → ℝ)} {w : ℕ → ℝ}
    (h : ∃! w' : ℕ → ℝ, (∀ i ∉ S, w' i = 0) ∧ ∀ e ∈ R, dot S e w' = 1)
    (hw : (∀ i ∉ S, w i = 0) ∧ ∀ e ∈ R, dot S e w = 1) : weightOf S R = w := by
  unfold weightOf; rw [dif_pos h]; exact h.unique h.exists.choose_spec hw


/-- A7-A9: the minimiser cannot exist (strictness, rows, record). -/
theorem min_contradiction (hd : 5 ≤ d) {m : ℝ} (hm : IsMinQ d m) (hmL : m < 1 / Lmax d)
    {S : Finset ℕ} (hSO : S ⊆ orbits d) {c x : ℕ → ℝ} (hT : Tp d S c x) (hq : Q d x = m)
    (hxpos : ∀ i ∈ S, 0 < x i) (_hcpos : ∀ i ∈ S, 0 < c i) : False := by
  obtain ⟨⟨hx0, hxs, hCS, hdot⟩, hcs, hc0⟩ := hT
  obtain ⟨hdot1, hM⟩ := tangency hm hSO hx0 hxs hxpos hq hCS hdot
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h; simp [dot] at hdot1
  obtain ⟨i0, hi0⟩ := hne
  have hmpos : 0 < m := hq ▸ Q_pos (fun i _ => hx0 i) (hSO hi0) (hxpos i0 hi0)
  obtain ⟨-, hge, hlt⟩ := R3_records hd
  have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hpos4 : 0 < 4 * ((d : ℝ) - 1) / d := div_pos (by linarith) hd0
  have hLpos : 0 < Lmax d := lt_of_lt_of_le hpos4 (hlt.le.trans hge)
  have hL4 : 4 * ((d : ℝ) - 1) / d < Lmax d := lt_of_lt_of_le hlt hge
  have hQlt : m < d / (4 * ((d : ℝ) - 1)) := by
    have h1 : 1 / Lmax d < 1 / (4 * ((d : ℝ) - 1) / d) := one_div_lt_one_div_of_lt hpos4 hL4
    rw [one_div_div] at h1
    exact hmL.trans h1
  have ht : tot d x = ∑ j ∈ S, x j := by
    rw [tot]; exact (Finset.sum_subset hSO (fun i _ hi => by simp [hxs i hi])).symm
  have htlt : tot d x < 1 / 2 :=
    R4_tot_lt (by omega) (fun i _ => hx0 i) (hq ▸ hQlt)
  have htpos : 0 < tot d x := by
    rw [ht]; exact Finset.sum_pos hxpos ⟨i0, hi0⟩
  have hmt : m < tot d x := by
    have := R4_upper (d := d) (fun i _ => hx0 i)
    rw [hq] at this
    nlinarith
  have hc1 : ∀ i ∈ S, 1 < c i := by
    intro i hi
    have h1 := hM i hi
    rw [← ht] at h1
    have hxi : 0 < x i / (mult d i : ℝ) := div_pos (hxpos i hi) (mult_pos d i)
    by_contra hcon
    have : m * c i ≤ m := by nlinarith [not_lt.1 hcon]
    linarith
  have hwpos : ∀ i ∈ S, 0 < wOf S c i := fun i hi => by
    simp only [wOf, hi, if_true]; linarith [hc1 i hi]
  have hE : ∀ e ∈ E d S, dot S e (wOf S c) ≤ 1 := fun e he => rows_le hSO ⟨i0, hi0⟩ hCS he
  -- rows
  let F : Finset (ℕ → ℝ) := (E d S).filter (fun e => dot S e (wOf S c) = 1)
  have hw0 : ∀ i ∉ S, wOf S c i = 0 := fun i hi => by simp [wOf, hi]
  have hspan : ∀ δ : ℕ → ℝ, (∀ i ∉ S, δ i = 0) → (∀ e ∈ F, dot S e δ = 0) → ∀ i, δ i = 0 := by
    intro δ hδs hδ
    exact rows_span hSO ⟨i0, hi0⟩ hm hx0 hxs hxpos hq hCS hdot1 hc1 hδs
      (fun e he hew => hδ e (by simp only [F, Finset.mem_filter]; exact ⟨he, hew⟩))
  obtain ⟨R, hRF, hRcard, hRuniq⟩ := P6 hw0 (fun e he => (Finset.mem_filter.1 he).2) hspan
  have hweight : weightOf S R = wOf S c :=
    weightOf_eq hRuniq ⟨hw0, fun e he => (Finset.mem_filter.1 (hRF he)).2⟩
  -- the record
  have hR2 := R2 (c := fun i => 1 + wOf S c i) hSO ⟨i0, hi0⟩ hxpos hxs (fun i hi => by
    rw [hq]
    have : 1 + wOf S c i = c i := by simp [wOf, hi]
    rw [this]; exact hM i hi)
  simp only [add_sub_cancel_left] at hR2
  have hRec : IsRecordSel d S R := by
    refine ⟨⟨fun e he => (Finset.mem_filter.1 (hRF he)).1, hRcard, hRuniq⟩, ?_, ?_, ?_⟩
    · intro i hi; rw [hweight]; exact hwpos i hi
    · intro e he; rw [hweight]; exact hE e he
    · intro i hi; rw [hweight, hR2.1 i hi, hq]; exact div_pos (hxpos i hi) hmpos
  have hmem : Dval d S (weightOf S R) ∈ records d := mem_records_iff.2 ⟨S, hSO, ⟨i0, hi0⟩, R, hRec, rfl⟩
  have hle := le_Lmax hmem
  rw [hweight, hR2.2, hq] at hle
  have h1 : 1 ≤ m * Lmax d := by
    rw [div_le_iff₀ hmpos] at hle; linarith
  have h2 : m * Lmax d < 1 := by
    rw [lt_div_iff₀ hLpos] at hmL; exact hmL
  linarith

/-- A (closed-ball claim): `x ≥ 0` supported on the orbits with `Q(x) ≤ 1/L` lies in
`conv({0} ∪ gens)` (separation, deletion, minimiser, tangency, spanning, strictness, record). -/
theorem A_claim (hd : 5 ≤ d) {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (hsupp : ∀ i, i ∉ orbits d → x i = 0)
    (hQ : Q d x ≤ 1 / Lmax d) : x ∈ convexHull ℝ (insert (0 : ℕ → ℝ) (gens d)) := by
  by_contra hxG
  obtain ⟨c1, hc1, hdot1⟩ := separation hsupp hxG
  obtain ⟨-, -, hlt⟩ := R3_records hd
  have hCS1 : CS d (orbits d) c1 := fun g hg _ => hc1 g hg
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hxG (subset_convexHull ℝ _ (Set.mem_insert _ _))
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h; push Not at h; exact hx0 (funext h)
  have hiO : i ∈ orbits d := by
    by_contra h; exact hi (hsupp i h)
  have hxi : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm hi)
  have hQpos : 0 < Q d x := Q_pos (fun j _ => hx j) hiO hxi
  set D := dot (orbits d) c1 x with hD
  have hTg : Tg d (orbits d) c1 (fun i => x i / D) := by
    refine ⟨fun j => div_nonneg (hx j) (by linarith), fun j hj => by simp [hsupp j hj], hCS1, ?_⟩
    rw [dot_div, div_self (by linarith : D ≠ 0)]
  obtain ⟨S', hS', c', x', hTp, hQ'⟩ := reduce_to_Tp (subset_refl _) hTg
  have hQ'lt : Q d x' < 1 / Lmax d := by
    have h1 : Q d (fun i => x i / D) < Q d x := by
      rw [Q_div]
      exact div_lt_self hQpos (by nlinarith)
    exact lt_of_le_of_lt hQ' (h1.trans_le hQ)
  obtain ⟨m, hm⟩ := exists_isMinQ (fun i hi => c_bound hi) ⟨S', hS'.trans (subset_refl _), c', x', hTp⟩
  have hmL : m < 1 / Lmax d := lt_of_le_of_lt (hm.2 S' hS' c' x' hTp) hQ'lt
  obtain ⟨S, hSO, c, x'', hT, hq, hxpos, hcpos⟩ := exists_good_min hm
  exact min_contradiction hd hm hmL hSO hT hq hxpos hcpos

/-- A (admissibility consequence): every DNN `a` with `a_0 = 1` and `sqDistance a ≤ ρ_d²` is CP. -/
theorem A_admissible (hd : 5 ≤ d) {a : ZMod d → ℝ} (h0 : a 0 = 1) (hDNN : DNN a)
    (hdist : sqDistance a ≤ rho d ^ 2) : CP a := by
  obtain ⟨x, hx, hsupp, rfl⟩ := F2 h0 hDNN
  obtain ⟨-, hge, hlt⟩ := R3_records hd
  have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have h4 : 0 < 4 * ((d : ℝ) - 1) / d := div_pos (by linarith) hd0
  have hL : 0 < Lmax d := lt_of_lt_of_le h4 (hlt.le.trans hge)
  rw [F1_sqDistance, rho_eq, Real.sq_sqrt (div_nonneg hd0.le hL.le), div_eq_mul_one_div] at hdist
  have hQ : Q d x ≤ 1 / Lmax d := le_of_mul_le_mul_left hdist hd0
  exact F8 (A_claim hd hx hsupp hQ)

end QI1
