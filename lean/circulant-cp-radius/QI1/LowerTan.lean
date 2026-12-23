import QI1.LowerMin

set_option linter.unusedSectionVars false

open Finset
noncomputable section
open scoped Classical
namespace QI1
variable {d : ℕ} [NeZero d]

theorem exists_eps {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (hb : ∀ i ∈ s, 0 < b i) :
    ∃ ε > 0, ∀ i ∈ s, ε * |a i| ≤ b i := by
  have hsum : 0 ≤ ∑ j ∈ s, |a j| / b j :=
    Finset.sum_nonneg (fun j hj => div_nonneg (abs_nonneg _) (hb j hj).le)
  refine ⟨1 / (1 + ∑ j ∈ s, |a j| / b j), by positivity, fun i hi => ?_⟩
  have hle : |a i| / b i ≤ ∑ j ∈ s, |a j| / b j :=
    Finset.single_le_sum (f := fun j => |a j| / b j)
      (fun j hj => div_nonneg (abs_nonneg _) (hb j hj).le) hi
  have hbi := hb i hi
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  have : |a i| = b i * (|a i| / b i) := by field_simp
  nlinarith

theorem quad_zero {B q ε0 : ℝ} (hε : 0 < ε0) (hq : 0 ≤ q)
    (h : ∀ ε : ℝ, |ε| ≤ ε0 → 0 ≤ 2 * ε * B + ε ^ 2 * q) : B = 0 := by
  by_contra hB
  rcases lt_or_gt_of_ne hB with hneg | hpos
  · set η := min ε0 (-B / (q + 1)) with hη
    have hη0 : 0 < η := lt_min hε (by apply div_pos <;> linarith)
    have hη1 : η ≤ ε0 := min_le_left _ _
    have hη2 : η ≤ -B / (q + 1) := min_le_right _ _
    have hη3 : η * (q + 1) ≤ -B := by rwa [le_div_iff₀ (by linarith)] at hη2
    have := h η (by rw [abs_of_pos hη0]; exact hη1)
    nlinarith
  · set η := min ε0 (B / (q + 1)) with hη
    have hη0 : 0 < η := lt_min hε (by apply div_pos <;> linarith)
    have hη1 : η ≤ ε0 := min_le_left _ _
    have hη2 : η ≤ B / (q + 1) := min_le_right _ _
    have hη3 : η * (q + 1) ≤ B := by rwa [le_div_iff₀ (by linarith)] at hη2
    have := h (-η) (by rw [abs_neg, abs_of_pos hη0]; exact hη1)
    nlinarith

theorem Q_of_supp {S : Finset ℕ} (hS : S ⊆ orbits d) {x : ℕ → ℝ} (hx : ∀ i ∉ S, x i = 0) :
    Q d x = (∑ i ∈ S, x i) ^ 2 + ∑ i ∈ S, x i ^ 2 / (mult d i : ℝ) := by
  unfold Q tot
  rw [← Finset.sum_subset hS (fun i _ hi => by simp [hx i hi]),
    ← Finset.sum_subset hS (fun i _ hi => by simp [hx i hi])]

/-- The bilinear form `δᵀ M_S x`. -/
def Bf (d : ℕ) (S : Finset ℕ) (x δ : ℕ → ℝ) : ℝ :=
  (∑ j ∈ S, x j) * (∑ j ∈ S, δ j) + ∑ j ∈ S, x j * δ j / (mult d j : ℝ)

theorem Q_eq_Bf {S : Finset ℕ} (hS : S ⊆ orbits d) {x : ℕ → ℝ} (hx : ∀ i ∉ S, x i = 0) :
    Q d x = Bf d S x x := by
  rw [Q_of_supp hS hx, Bf, sq]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem Q_add_smul {S : Finset ℕ} (hS : S ⊆ orbits d) {x δ : ℕ → ℝ} (hx : ∀ i ∉ S, x i = 0)
    (hδ : ∀ i ∉ S, δ i = 0) (ε : ℝ) :
    Q d (fun i => x i + ε * δ i) = Q d x + 2 * ε * Bf d S x δ + ε ^ 2 * Q d δ := by
  have hxd : ∀ i ∉ S, x i + ε * δ i = 0 := fun i hi => by simp [hx i hi, hδ i hi]
  rw [Q_eq_Bf hS (x := fun i => x i + ε * δ i) hxd, Q_eq_Bf hS hx, Q_eq_Bf hS hδ]
  unfold Bf
  have h1 : ∑ j ∈ S, (x j + ε * δ j) = ∑ j ∈ S, x j + ε * ∑ j ∈ S, δ j := by
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  have h2 : ∑ j ∈ S, (x j + ε * δ j) * (x j + ε * δ j) / (mult d j : ℝ) =
      ∑ j ∈ S, x j * x j / (mult d j : ℝ) + 2 * ε * ∑ j ∈ S, x j * δ j / (mult d j : ℝ)
        + ε ^ 2 * ∑ j ∈ S, δ j * δ j / (mult d j : ℝ) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [h1, h2]; ring

theorem Q_nonneg (x : ℕ → ℝ) : 0 ≤ Q d x := le_trans (sq_nonneg _) (tot_sq_le_Q x)

theorem Bf_sub_smul {S : Finset ℕ} (x δ : ℕ → ℝ) (k : ℝ) :
    Bf d S x (fun j => δ j - k * x j) = Bf d S x δ - k * Bf d S x x := by
  unfold Bf
  have h1 : ∑ j ∈ S, (δ j - k * x j) = ∑ j ∈ S, δ j - k * ∑ j ∈ S, x j := by
    simp [Finset.sum_sub_distrib, Finset.mul_sum]
  have h2 : ∑ j ∈ S, x j * (δ j - k * x j) / (mult d j : ℝ) =
      ∑ j ∈ S, x j * δ j / (mult d j : ℝ) - k * ∑ j ∈ S, x j * x j / (mult d j : ℝ) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [h1, h2]; ring

/-- A5 core: first-order optimality at the minimiser. -/
theorem tangency_core {m : ℝ} (hm : IsMinQ d m) {S : Finset ℕ} (hSO : S ⊆ orbits d)
    {x c' : ℕ → ℝ} (_hx0 : ∀ i, 0 ≤ x i) (hxs : ∀ i ∉ S, x i = 0) (hxpos : ∀ i ∈ S, 0 < x i)
    (hQ : Q d x = m) (hCS : CS d S c') (hdot : dot S c' x = 1) {δ : ℕ → ℝ}
    (hδs : ∀ i ∉ S, δ i = 0) (hδ : dot S c' δ = 0) : Bf d S x δ = 0 := by
  obtain ⟨ε0, hε0, hε⟩ := exists_eps S δ x hxpos
  refine quad_zero (q := Q d δ) hε0 (Q_nonneg δ) (fun ε hε' => ?_)
  have hy0 : ∀ i, 0 ≤ x i + ε * δ i := by
    intro i
    by_cases hi : i ∈ S
    · have h1 := hε i hi
      have h2 : -(|ε| * |δ i|) ≤ ε * δ i := by rw [← abs_mul]; exact neg_abs_le _
      have h3 : |ε| * |δ i| ≤ ε0 * |δ i| := mul_le_mul_of_nonneg_right hε' (abs_nonneg _)
      linarith
    · simp [hxs i hi, hδs i hi]
  have hT : Tg d S c' (fun i => x i + ε * δ i) := by
    refine ⟨hy0, fun i hi => by simp [hxs i hi, hδs i hi], hCS, ?_⟩
    have : dot S c' (fun i => x i + ε * δ i) = dot S c' x + ε * dot S c' δ := by
      unfold dot; simp [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
    rw [this, hdot, hδ]; norm_num
  have := hm.le_Tg hSO hT
  rw [Q_add_smul hSO hxs hδs, hQ] at this
  linarith

end QI1
