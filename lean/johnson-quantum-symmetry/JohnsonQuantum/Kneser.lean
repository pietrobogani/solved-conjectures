import JohnsonQuantum.TheoremE

/-! Examples of Theorem E: Kneser graphs and complements. -/

namespace JohnsonQuantum

open Finset Matrix

universe w

variable {n r j : ℕ}

/-- The Kneser graph `K(n, r)`: the `r`-subsets of an `n`-set, adjacent when disjoint. -/
def kneser (n r : ℕ) : SimpleGraph (KSet n r) where
  Adj x y := x ≠ y ∧ Disjoint x.1 y.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **K1.** For harmonic `φ`, the sum over the sets avoiding `s` is `(-1) ^ j` times the sum over
the sets inside `s`. -/
lemma IsHarmonic.sum_disjoint {φ : KSet n j → ℝ} (h : IsHarmonic φ) (s : Finset (Fin n)) :
    ∑ z : KSet n j with Disjoint z.1 s, φ z = (-1) ^ j * ∑ z : KSet n j with z.1 ⊆ s, φ z := by
  have ind : ∀ z : KSet n j, (if Disjoint z.1 s then φ z else 0)
      = ∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card * (if T ⊆ z.1 then φ z else 0) := by
    intro z
    have e : s.powerset.filter (fun T => T ⊆ z.1) = (s ∩ z.1).powerset := by
      ext T
      simp only [mem_filter, mem_powerset, subset_inter_iff]
    have e0 : s ∩ z.1 = ∅ ↔ Disjoint z.1 s := by
      rw [← disjoint_iff_inter_eq_empty, disjoint_comm]
    have q : ∑ T ∈ (s ∩ z.1).powerset, (-1 : ℝ) ^ T.card
        = if Disjoint z.1 s then 1 else 0 := by
      have := congrArg (Int.cast (R := ℝ)) (sum_powerset_neg_one_pow_card (x := s ∩ z.1))
      push_cast at this
      rw [this]
      simp only [e0]
    simp only [mul_ite, mul_zero]
    rw [← sum_filter, e, ← sum_mul, q, ite_mul, one_mul, zero_mul]
  have inner : ∀ T : Finset (Fin n), (∑ z : KSet n j with T ⊆ z.1, φ z)
      = ∑ z : KSet n j, if z.1 = T then φ z else 0 := by
    intro T
    rcases lt_trichotomy T.card j with hT | hT | hT
    · rw [h.sum_supset T hT, sum_eq_zero]
      intro z _
      exact if_neg fun e => by rw [← e, z.2] at hT; exact lt_irrefl _ hT
    · rw [sum_filter]
      refine sum_congr rfl fun z _ => if_congr ⟨fun hz => ?_, fun e => e ▸ Subset.rfl⟩ rfl rfl
      exact (eq_of_subset_of_card_le hz (by rw [z.2, hT])).symm
    · have big : ∀ z : KSet n j, ¬T ⊆ z.1 := fun z hz => by
        have := card_le_card hz
        rw [z.2] at this
        omega
      rw [sum_filter, sum_eq_zero fun z _ => if_neg (big z), sum_eq_zero]
      intro z _
      exact if_neg fun e : z.1 = T => big z (by rw [e])
  rw [sum_filter, sum_filter]
  simp only [ind]
  have outer : ∀ T ∈ s.powerset,
      (∑ z : KSet n j, (-1 : ℝ) ^ T.card * (if T ⊆ z.1 then φ z else 0))
        = ∑ z : KSet n j, (-1 : ℝ) ^ T.card * (if z.1 = T then φ z else 0) := by
    intro T _
    rw [← mul_sum, ← mul_sum, ← sum_filter, inner]
  rw [sum_comm, sum_congr rfl outer, sum_comm, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_powerset, z.2]

/-- **K2.** The eigenvalue of the Kneser graph in degree `j`. -/
lemma kneser_mulVec_lift [DecidableRel (kneser n r).Adj] (hr : 1 ≤ r) (hjr : j ≤ r)
    {φ : KSet n j → ℝ} (h : IsHarmonic φ) :
    (kneser n r).adjMatrix ℝ *ᵥ lift r φ
      = ((-1) ^ j * ((n - r - j).choose (r - j) : ℝ)) • lift r φ := by
  funext x
  have adj : ∀ y, (kneser n r).Adj x y ↔ Disjoint y.1 x.1 := by
    intro y
    refine ⟨fun a => a.2.symm, fun d => ⟨fun e => ?_, d.symm⟩⟩
    rw [← e, disjoint_self_iff_empty] at d
    have := x.2
    rw [d, card_empty] at this
    omega
  have count : ∀ z : KSet n j, (univ.filter fun y : KSet n r => z.1 ⊆ y.1 ∧ Disjoint y.1 x.1).card
      = if Disjoint z.1 x.1 then (n - r - j).choose (r - j) else 0 := by
    intro z
    split_ifs with hz
    · have hc : (x.1 ∪ z.1)ᶜ.card = n - r - j := by
        rw [card_compl, Fintype.card_fin, card_union_of_disjoint hz.symm, x.2, z.2, Nat.sub_sub]
      rw [← hc, ← card_powersetCard]
      refine card_bij (fun y _ => y.1 \ z.1) (fun y hy => ?_) (fun y hy y' hy' e => ?_)
        (fun t ht => ?_)
      · obtain ⟨-, hzy, hyx⟩ := mem_filter.1 hy
        rw [mem_powersetCard, card_sdiff_of_subset hzy, y.2, z.2]
        refine ⟨fun a ha => ?_, rfl⟩
        rw [mem_sdiff] at ha
        rw [mem_compl, mem_union, not_or]
        exact ⟨disjoint_left.1 hyx ha.1, ha.2⟩
      · refine Subtype.ext ?_
        rw [← sdiff_union_of_subset (mem_filter.1 hy).2.1, e,
          sdiff_union_of_subset (mem_filter.1 hy').2.1]
      · obtain ⟨ht, htc⟩ := mem_powersetCard.1 ht
        have dx : Disjoint t x.1 := disjoint_left.2 fun a ha hax =>
          mem_compl.1 (ht ha) (mem_union_left _ hax)
        have dz : Disjoint t z.1 := disjoint_left.2 fun a ha haz =>
          mem_compl.1 (ht ha) (mem_union_right _ haz)
        refine ⟨⟨t ∪ z.1, by rw [card_union_of_disjoint dz, htc, z.2]; omega⟩,
          mem_filter.2 ⟨mem_univ _, subset_union_right, disjoint_union_left.2 ⟨dx, hz⟩⟩, ?_⟩
        exact union_sdiff_cancel_right dz
    · rw [card_eq_zero, filter_eq_empty_iff]
      exact fun y _ hy => hz (disjoint_of_subset_left hy.1 hy.2)
  have key : ∑ y : KSet n r with Disjoint y.1 x.1, lift r φ y
      = ((n - r - j).choose (r - j) : ℝ) * ∑ z : KSet n j with Disjoint z.1 x.1, φ z := by
    simp only [lift]
    simp only [sum_filter]
    rw [mul_sum]
    have : ∀ y : KSet n r,
        (if Disjoint y.1 x.1 then ∑ z : KSet n j, if z.1 ⊆ y.1 then φ z else 0 else 0)
          = ∑ z : KSet n j, if z.1 ⊆ y.1 ∧ Disjoint y.1 x.1 then φ z else 0 := by
      intro y
      split_ifs with d <;> simp [d]
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_filter, sum_const, count, nsmul_eq_mul]
    split_ifs <;> simp
  rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  have e : (kneser n r).neighborFinset x = univ.filter fun y : KSet n r => Disjoint y.1 x.1 := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, adj, mem_filter, mem_univ, true_and]
  rw [e, key, h.sum_disjoint, lift]
  ring

/-- **K3.** Kneser graphs `K(n, r)` with `n > 2r ≥ 4` have no quantum symmetry. -/
theorem not_hasQuantumSymmetry_kneser {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r < n) :
    ¬ HasQuantumSymmetry.{w} (kneser n r) := by
  classical
  have hG : IsSchemeGraph (kneser n r) := ⟨fun k => k = 0, fun x y => by
    simp only [kneser, card_eq_zero, disjoint_iff_inter_eq_empty]⟩
  refine theorem_E hr (by omega) (by omega) _ hG ((-1) ^ 1 * ((n - r - 1).choose (r - 1) : ℝ))
    (fun φ hφ => kneser_mulVec_lift (by omega) (by omega) hφ) fun j hj2 hj φ hφ nz e => ?_
  have hjr : j ≤ r := hj.trans (min_le_left _ _)
  rw [kneser_mulVec_lift (by omega) hjr hφ] at e
  have eq := congrArg abs (smul_left_injective ℝ nz e)
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
    Nat.cast_inj] at eq
  obtain ⟨d, rfl⟩ : ∃ d, n = 2 * r + d + 1 := ⟨n - 2 * r - 1, by omega⟩
  have shift : ∀ i ≤ r, (2 * r + d + 1 - r - i).choose (r - i) = (d + 1 + (r - i)).choose (d + 1) := by
    intro i hi
    rw [show 2 * r + d + 1 - r - i = d + 1 + (r - i) by omega, Nat.choose_symm_add]
  rw [shift j hjr, shift 1 (by omega)] at eq
  have le : (d + 1 + (r - j)).choose (d + 1) ≤ (d + 1 + (r - 2)).choose (d + 1) :=
    Nat.choose_le_choose _ (by omega)
  have lt : (d + 1 + (r - 2)).choose (d + 1) < (d + 1 + (r - 1)).choose (d + 1) := by
    rw [show d + 1 + (r - 1) = d + 1 + (r - 2) + 1 by omega, Nat.choose_succ_succ']
    exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))
  omega

private lemma hasQuantumSymmetry_compl {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : HasQuantumSymmetry.{w} G) : HasQuantumSymmetry.{w} Gᶜ := by
  classical
  obtain ⟨B, _, u, hu, hcomm, hne⟩ := h
  refine ⟨B, inferInstance, u, hu, ?_, hne⟩
  let J : Matrix V V B := Matrix.of fun _ _ => 1
  have hJ : Commute u J := by
    ext x y
    simp only [J, mul_apply, of_apply, mul_one, one_mul, hu.row_sum, hu.col_sum]
  have e : Gᶜ.adjMatrix B = J - 1 - G.adjMatrix B := by
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp [J]
    · by_cases ha : G.Adj x y <;> simp [J, hxy, ha]
  have hA : Commute u (G.adjMatrix B) := by
    show u * _ = _ * u
    convert hcomm
  have : Commute u (Gᶜ.adjMatrix B) := by
    rw [e]
    exact (hJ.sub_right (Commute.one_right u)).sub_right hA
  convert this.eq <;> rfl

/-- **K4.** A graph has quantum symmetry exactly when its complement does. -/
theorem hasQuantumSymmetry_compl_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    HasQuantumSymmetry.{w} Gᶜ ↔ HasQuantumSymmetry.{w} G :=
  ⟨fun h => by simpa only [compl_compl] using hasQuantumSymmetry_compl Gᶜ h,
    hasQuantumSymmetry_compl G⟩

end JohnsonQuantum
