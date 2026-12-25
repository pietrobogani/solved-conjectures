import HJS.NotQuestion

/-! Four unit vectors in `E3` whose projections sum to `1 + proj t`: the Gram matrix identity and
the resulting orthogonality cases. -/

namespace HJS.SixRays

open Matrix

/-- If `∑ ⟪p i, x⟫ p i = x + ⟪t, x⟫ t` for unit vectors, then the Gram matrix of `p`, corrected by
`a i * a j / 2` with `a i = ⟪t, p i⟫`, is `1 - y yᵀ`. -/
theorem gram_structure (p : Fin 4 → E3) (t : E3) (hp : ∀ i, ‖p i‖ = 1) (ht : ‖t‖ = 1)
    (h : ∀ x : E3, ∑ i, inner ℝ (p i) x • p i = x + inner ℝ t x • t) :
    ∃ y : Fin 4 → ℝ, (∀ i j, inner ℝ (p i) (p j)
      - inner ℝ t (p i) * inner ℝ t (p j) / 2 = (if i = j then 1 else 0) - y i * y j) := by
  have htt : inner ℝ t t = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, ht, one_pow]
  have hpp : ∀ i, inner ℝ (p i) (p i) = (1 : ℝ) := fun i => by
    rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have key : ∀ x z : E3, ∑ j, inner ℝ (p j) x * inner ℝ z (p j)
      = inner ℝ z x + inner ℝ t x * inner ℝ z t := by
    intro x z
    have := congrArg (fun v => inner ℝ z v) (h x)
    simpa only [inner_sum, inner_add_right, real_inner_smul_right] using this
  have hgg : ∀ i k, ∑ j, inner ℝ (p i) (p j) * inner ℝ (p j) (p k)
      = inner ℝ (p i) (p k) + inner ℝ t (p i) * inner ℝ t (p k) := by
    intro i k
    have := key (p k) (p i)
    rw [real_inner_comm t (p i)] at this
    rw [mul_comm (inner ℝ t (p i)), ← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hga : ∀ i, ∑ j, inner ℝ (p i) (p j) * inner ℝ t (p j) = 2 * inner ℝ t (p i) := by
    intro i
    have := key t (p i)
    rw [htt, one_mul] at this
    rw [two_mul, real_inner_comm (p i) t, ← this]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm t (p j), mul_comm]
  have haa : ∑ j, inner ℝ t (p j) * inner ℝ t (p j) = 2 := by
    have := key t t
    rw [htt, one_mul] at this
    rw [show (2 : ℝ) = 1 + 1 by norm_num, ← this]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm t (p j)]
  have hdep : ¬ LinearIndependent ℝ p := fun hl => by
    simpa using hl.fintype_card_le_finrank
  obtain ⟨c, hc, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 hdep
  have hs : 0 < ∑ i, c i * c i :=
    Finset.sum_pos' (fun i _ => mul_self_nonneg _)
      ⟨i0, Finset.mem_univ _, mul_self_pos.2 hi0⟩
  obtain ⟨y, hy, hyy⟩ : ∃ y : Fin 4 → ℝ, ∑ i, y i • p i = 0 ∧ ∑ i, y i * y i = 1 := by
    set r := Real.sqrt (∑ i, c i * c i) with hr
    refine ⟨fun i => r⁻¹ * c i, ?_, ?_⟩
    · simp only [mul_smul, ← Finset.smul_sum, hc, smul_zero]
    · have hrr : r * r = ∑ i, c i * c i := Real.mul_self_sqrt hs.le
      calc ∑ i, r⁻¹ * c i * (r⁻¹ * c i) = (r * r)⁻¹ * ∑ i, c i * c i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [mul_inv]; ring
        _ = 1 := by rw [hrr, inv_mul_cancel₀ hs.ne']
  have hgy : ∀ i, ∑ j, inner ℝ (p i) (p j) * y j = 0 := by
    intro i
    have := congrArg (fun v => inner ℝ (p i) v) hy
    simp only [inner_sum, real_inner_smul_right, inner_zero_right] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hay : ∑ j, inner ℝ t (p j) * y j = 0 := by
    have := congrArg (fun v => inner ℝ t v) hy
    simp only [inner_sum, real_inner_smul_right, inner_zero_right] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  set M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j =>
    inner ℝ (p i) (p j) - inner ℝ t (p i) * inner ℝ t (p j) / 2 with hM
  set Y : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => y i * y j with hY
  have hMs : ∀ i j, M i j = M j i := fun i j => by
    simp only [hM, of_apply]
    rw [real_inner_comm (p i) (p j), mul_comm (inner ℝ t (p i))]
  have hMM : M * M = M := by
    ext i k
    have e : ∀ j, M i j * M j k
        = inner ℝ (p i) (p j) * inner ℝ (p j) (p k)
          - inner ℝ t (p k) / 2 * (inner ℝ (p i) (p j) * inner ℝ t (p j))
          - inner ℝ t (p i) / 2 * (inner ℝ (p k) (p j) * inner ℝ t (p j))
          + inner ℝ t (p i) * inner ℝ t (p k) / 4 * (inner ℝ t (p j) * inner ℝ t (p j)) := by
      intro j
      simp only [hM, of_apply]
      rw [real_inner_comm (p k) (p j)]
      ring
    rw [mul_apply, Finset.sum_congr rfl fun j _ => e j]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hgg, hga, haa]
    simp only [hM, of_apply]
    ring
  have hYY : Y * Y = Y := by
    ext i k
    have e : ∀ j, Y i j * Y j k = y i * y k * (y j * y j) := fun j => by
      simp only [hY, of_apply]; ring
    rw [mul_apply, Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, hyy, mul_one]
    simp only [hY, of_apply]
  have hMY : M * Y = 0 := by
    ext i k
    have e : ∀ j, M i j * Y j k
        = y k * (inner ℝ (p i) (p j) * y j)
          - inner ℝ t (p i) / 2 * y k * (inner ℝ t (p j) * y j) := fun j => by
      simp only [hM, hY, of_apply]; ring
    rw [mul_apply, Finset.sum_congr rfl fun j _ => e j]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hgy, hay, mul_zero, sub_zero,
      Matrix.zero_apply]
  have hMt : Mᵀ = M := by
    ext i j; exact hMs j i
  have hYt : Yᵀ = Y := by
    ext i j; simp only [hY, transpose_apply, of_apply, mul_comm]
  have hYM : Y * M = 0 := by
    have := congrArg transpose hMY
    rwa [transpose_mul, hMt, hYt, transpose_zero] at this
  set K : Matrix (Fin 4) (Fin 4) ℝ := 1 - M - Y with hK
  have hKK : K * K = K := by
    simp only [hK, sub_mul, mul_sub, one_mul, mul_one, hMM, hYY, hMY, hYM]
    abel
  have htrM : trace M = 3 := by
    have e : ∀ j, M j j = 1 - (inner ℝ t (p j) * inner ℝ t (p j)) / 2 := fun j => by
      simp only [hM, of_apply, hpp]
    simp only [trace, diag_apply]
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, ← Finset.sum_div, haa]
    norm_num
  have htrY : trace Y = 1 := by
    simpa only [trace, diag_apply, hY, of_apply] using hyy
  have htrK : trace K = 0 := by
    rw [hK, trace_sub, trace_sub, trace_one, htrM, htrY]
    norm_num
  have hKs : ∀ i j, K j i = K i j := by
    have : Kᵀ = K := by rw [hK, transpose_sub, transpose_sub, transpose_one, hMt, hYt]
    intro i j
    exact congrFun (congrFun this i) j
  have hrow : ∀ i, ∑ j, K i j * K i j = K i i := fun i => by
    have := congrFun (congrFun hKK i) i
    rw [mul_apply] at this
    refine (Finset.sum_congr rfl fun j _ => ?_).trans this
    rw [hKs i j]
  have hsq : ∑ i, ∑ j, K i j * K i j = 0 := by
    simp only [hrow]
    exact htrK
  have hK0 : ∀ i j, K i j = 0 := by
    intro i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_self_nonneg (K i j)).1 hsq i (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_self_nonneg (K i j)).1 h1 j (Finset.mem_univ _)
    exact mul_self_eq_zero.1 h2
  refine ⟨y, fun i j => ?_⟩
  have := hK0 i j
  simp only [hK, Matrix.sub_apply, Matrix.one_apply, hM, hY, of_apply] at this
  linarith

/-- Among four two-valued labels, three agree or they agree in two pairs. -/
private theorem four_bool (f : Fin 4 → Bool) : ∃ a b c d : Fin 4,
    Function.Injective ![a, b, c, d] ∧
      (f a = f b ∧ f a = f c ∧ f b = f c ∨ f a = f b ∧ f c = f d) := by
  revert f; decide

/-- Under the hypotheses of `gram_structure`, either three of the four vectors are pairwise
orthogonal, or they split into two orthogonal pairs. -/
theorem four_lines_cases (p : Fin 4 → E3) (t : E3) (hp : ∀ i, ‖p i‖ = 1) (ht : ‖t‖ = 1)
    (h : ∀ x : E3, ∑ i, inner ℝ (p i) x • p i = x + inner ℝ t x • t) :
    (∃ e : Equiv.Perm (Fin 4), inner ℝ (p (e 0)) (p (e 1)) = 0 ∧
        inner ℝ (p (e 0)) (p (e 2)) = 0 ∧ inner ℝ (p (e 1)) (p (e 2)) = 0) ∨
      (∃ e : Equiv.Perm (Fin 4), inner ℝ (p (e 0)) (p (e 1)) = 0 ∧
        inner ℝ (p (e 2)) (p (e 3)) = 0) := by
  classical
  obtain ⟨y, hy⟩ := gram_structure p t hp ht h
  set s := Real.sqrt 2 with hs
  have hss : s * s = 2 := Real.mul_self_sqrt (by norm_num)
  have ha : ∀ i, inner ℝ t (p i) = s * y i ∨ inner ℝ t (p i) = -(s * y i) := by
    intro i
    have h1 := hy i i
    rw [if_pos rfl, real_inner_self_eq_norm_sq, hp, one_pow] at h1
    apply mul_self_eq_mul_self_iff.1
    linear_combination (-2 : ℝ) * h1 - y i * y i * hss
  set f : Fin 4 → Bool := fun i => decide (inner ℝ t (p i) = s * y i) with hf
  have horth : ∀ i j, i ≠ j → f i = f j → inner ℝ (p i) (p j) = 0 := by
    intro i j hij hfij
    have hprod : inner ℝ t (p i) * inner ℝ t (p j) = 2 * (y i * y j) := by
      simp only [hf, decide_eq_decide] at hfij
      by_cases hi : inner ℝ t (p i) = s * y i
      · rw [hi, hfij.1 hi]
        linear_combination y i * y j * hss
      · rw [(ha i).resolve_left hi, (ha j).resolve_left (mt hfij.2 hi)]
        linear_combination y i * y j * hss
    have h1 := hy i j
    rw [if_neg hij, hprod] at h1
    linarith
  obtain ⟨a, b, c, d, hinj, hcase⟩ := four_bool f
  set e : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective ![a, b, c, d] (Finite.injective_iff_bijective.1 hinj) with he
  have h0 : e 0 = a := rfl
  have h1 : e 1 = b := rfl
  have h2 : e 2 = c := rfl
  have h3 : e 3 = d := rfl
  have hne : ∀ i j : Fin 4, i ≠ j → e i ≠ e j := fun i j hij => e.injective.ne hij
  rcases hcase with ⟨hab, hac, hbc⟩ | ⟨hab, hcd⟩
  · exact Or.inl ⟨e, horth _ _ (hne 0 1 (by decide)) hab, horth _ _ (hne 0 2 (by decide)) hac,
      horth _ _ (hne 1 2 (by decide)) hbc⟩
  · exact Or.inr ⟨e, horth _ _ (hne 0 1 (by decide)) hab, horth _ _ (hne 2 3 (by decide)) hcd⟩

end HJS.SixRays
