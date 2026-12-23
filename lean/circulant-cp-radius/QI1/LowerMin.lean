import QI1.LowerBasic

set_option linter.unusedSectionVars false

open Finset
noncomputable section
open scoped Classical
namespace QI1
variable {d : ℕ} [NeZero d]

/-- `c` satisfies the generator constraints on `S`: `c · g ≤ 1` for every generator supported in `S`. -/
def CS (d : ℕ) [NeZero d] (S : Finset ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ g ∈ gens d, (∀ i ∉ S, g i = 0) → dot S c g ≤ 1

/-- The set `T` in (A2): `x ≥ 0` supported on `S`, `c ∈ C_S`, `c · x ≥ 1`. -/
def Tg (d : ℕ) [NeZero d] (S : Finset ℕ) (c x : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∀ i ∉ S, x i = 0) ∧ CS d S c ∧ 1 ≤ dot S c x

/-- The set `T⁺` in (A2): additionally `c ≥ 0` on `S` and `c = 0` off `S`. -/
def Tp (d : ℕ) [NeZero d] (S : Finset ℕ) (c x : ℕ → ℝ) : Prop :=
  Tg d S c x ∧ (∀ i ∉ S, c i = 0) ∧ ∀ i ∈ S, 0 ≤ c i

/-- Restriction to `S` (zero off `S`). -/
def restr (S : Finset ℕ) (f : ℕ → ℝ) : ℕ → ℝ := fun i => if i ∈ S then f i else 0

/-- `m` is the minimum of `Q` over `T⁺` (A3). -/
def IsMinQ (d : ℕ) [NeZero d] (m : ℝ) : Prop :=
  (∃ S ⊆ orbits d, ∃ c x, Tp d S c x ∧ Q d x = m) ∧
    ∀ S ⊆ orbits d, ∀ c x, Tp d S c x → m ≤ Q d x

theorem Q_mono {x y : ℕ → ℝ} (h0 : ∀ i ∈ orbits d, 0 ≤ y i) (hle : ∀ i ∈ orbits d, y i ≤ x i) :
    Q d y ≤ Q d x := by
  have ht : tot d y ≤ tot d x := Finset.sum_le_sum hle
  have ht0 : 0 ≤ tot d y := Finset.sum_nonneg h0
  unfold Q
  have h1 : tot d y ^ 2 ≤ tot d x ^ 2 := pow_le_pow_left₀ ht0 ht 2
  have h2 : ∑ i ∈ orbits d, y i ^ 2 / (mult d i : ℝ) ≤ ∑ i ∈ orbits d, x i ^ 2 / (mult d i : ℝ) :=
    Finset.sum_le_sum (fun i hi => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (h0 i hi) (hle i hi) 2) (mult_pos d i).le)
  linarith

theorem tot_sq_le_Q (x : ℕ → ℝ) : tot d x ^ 2 ≤ Q d x := by
  unfold Q
  have : 0 ≤ ∑ i ∈ orbits d, x i ^ 2 / (mult d i : ℝ) :=
    Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (mult_pos d i).le)
  linarith

theorem Q_pos {x : ℕ → ℝ} (hx : ∀ i ∈ orbits d, 0 ≤ x i) {i : ℕ} (hi : i ∈ orbits d)
    (hxi : 0 < x i) : 0 < Q d x := by
  have : 0 < tot d x := lt_of_lt_of_le hxi (Finset.single_le_sum (f := x) hx hi)
  exact lt_of_lt_of_le (by positivity) (tot_sq_le_Q x)

theorem delete_coords {S S' : Finset ℕ} (hS' : S' ⊆ S) (_hSO : S ⊆ orbits d) {c x : ℕ → ℝ}
    (h : Tg d S c x) (hdel : ∀ i ∈ S, i ∉ S' → c i * x i ≤ 0) :
    Tg d S' (restr S' c) (restr S' x) ∧ Q d (restr S' x) ≤ Q d x := by
  obtain ⟨hx0, hxs, hCS, hdot⟩ := h
  refine ⟨⟨fun i => ?_, fun i hi => by simp [restr, hi], fun g hg hgs => ?_, ?_⟩, ?_⟩
  · unfold restr; split_ifs
    · exact hx0 i
    · exact le_rfl
  · have hdotg : dot S' (restr S' c) g = dot S c g := by
      unfold dot
      rw [← Finset.sum_subset hS' (fun i hiS hiS' => by simp [hgs i hiS'])]
      exact Finset.sum_congr rfl (fun i hi => by simp [restr, hi])
    rw [hdotg]
    exact hCS g hg (fun i hi => hgs i (fun h => hi (hS' h)))
  · have e : dot S' (restr S' c) (restr S' x) = ∑ i ∈ S', c i * x i :=
      Finset.sum_congr rfl (fun i hi => by simp [restr, hi])
    have e2 : dot S c x = ∑ i ∈ S \ S', c i * x i + ∑ i ∈ S', c i * x i := by
      unfold dot; rw [Finset.sum_sdiff hS']
    have : ∑ i ∈ S \ S', c i * x i ≤ 0 :=
      Finset.sum_nonpos (fun i hi => hdel i (Finset.mem_sdiff.1 hi).1 (Finset.mem_sdiff.1 hi).2)
    linarith
  · exact Q_mono (fun i _ => by unfold restr; split_ifs <;> [exact hx0 i; exact le_rfl])
      (fun i _ => by unfold restr; split_ifs <;> [exact le_rfl; exact hx0 i])

/-- A2: deletion of nonpositive normal coordinates. -/
theorem reduce_to_Tp {S : Finset ℕ} (hSO : S ⊆ orbits d) {c x : ℕ → ℝ} (h : Tg d S c x) :
    ∃ S' ⊆ S, ∃ c' x', Tp d S' c' x' ∧ Q d x' ≤ Q d x := by
  have hdel : ∀ i ∈ S, i ∉ S.filter (fun i => 0 < c i) → c i * x i ≤ 0 := by
    intro i hi hni
    have : c i ≤ 0 := by
      by_contra hc; exact hni (Finset.mem_filter.2 ⟨hi, not_le.1 hc⟩)
    exact mul_nonpos_of_nonpos_of_nonneg this (h.1 i)
  obtain ⟨hT, hQ⟩ := delete_coords (Finset.filter_subset _ _) hSO h hdel
  refine ⟨S.filter (fun i => 0 < c i), Finset.filter_subset _ _, restr _ c, restr _ x,
    ⟨hT, fun i hi => by simp [restr, hi], fun i hi => ?_⟩, hQ⟩
  simp only [restr, hi, if_true]
  exact (Finset.mem_filter.1 hi).2.le

theorem IsMinQ.le_Tg {m : ℝ} (hm : IsMinQ d m) {S : Finset ℕ} (hSO : S ⊆ orbits d) {c x : ℕ → ℝ}
    (h : Tg d S c x) : m ≤ Q d x := by
  obtain ⟨S', hS', c', x', hT, hQ⟩ := reduce_to_Tp hSO h
  exact (hm.2 S' (hS'.trans hSO) c' x' hT).trans hQ

end QI1
