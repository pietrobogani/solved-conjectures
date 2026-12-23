import JohnsonQuantum.Core
import JohnsonQuantum.Scheme

namespace JohnsonQuantum

open Finset Matrix

universe w

variable {n r : ℕ}

/-- `G` is a graph on the `r`-subsets whose adjacency depends only on the size of the
intersection. -/
def IsSchemeGraph {n r : ℕ} (G : SimpleGraph (KSet n r)) : Prop :=
  ∃ a : ℕ → Prop, ∀ x y, G.Adj x y ↔ x ≠ y ∧ a (x.1 ∩ y.1).card

lemma IsSchemeGraph.adjMatrix_eq {G : SimpleGraph (KSet n r)} [DecidableRel G.Adj]
    (hG : IsSchemeGraph G) : ∃ a : ℕ → ℝ, G.adjMatrix ℝ = interMatrix n r a := by
  classical
  obtain ⟨a, ha⟩ := hG
  refine ⟨fun k => if k ≠ r ∧ a k then 1 else 0, ?_⟩
  ext x y
  have e : x ≠ y ↔ (x.1 ∩ y.1).card ≠ r := by
    refine not_congr ⟨fun h => by rw [h, inter_self, y.2], fun h => Subtype.ext ?_⟩
    have h1 : x.1 ∩ y.1 = x.1 := eq_of_subset_of_card_le inter_subset_left (by rw [x.2, h])
    exact eq_of_subset_of_card_le (inter_eq_left.1 h1) (by rw [x.2, y.2])
  simp only [SimpleGraph.adjMatrix_apply, interMatrix, of_apply, ha, e]

theorem exists_theta_one {G : SimpleGraph (KSet n r)} (hG : IsSchemeGraph G) [DecidableRel G.Adj] :
    ∃ θ : ℝ, ∀ φ : KSet n 1 → ℝ, IsHarmonic φ → G.adjMatrix ℝ *ᵥ lift r φ = θ • lift r φ := by
  classical
  obtain ⟨a, hA⟩ := hG.adjMatrix_eq
  let c : KSet n r → Fin n → ℝ := fun x k =>
    ∑ y : KSet n r with k ∈ y.1, a (x.1 ∩ y.1).card
  have inv : ∀ (π : Equiv.Perm (Fin n)) x k, c (permKSet π x) (π k) = c x k := by
    intro π x k
    simp only [c, sum_filter]
    symm
    refine Fintype.sum_equiv (permKSet π) _ _ fun y => ?_
    simp only [mem_permKSet, card_permKSet_inter]
  have same : ∀ x k x' k', (k ∈ x.1 ↔ k' ∈ x'.1) → c x k = c x' k' := by
    intro x k x' k' h
    obtain ⟨π, hπ, hx⟩ := exists_swap x x'
    have e : permKSet π x = x' := by
      refine Subtype.ext ?_
      ext b
      rw [← hπ b, mem_permKSet, hx]
    have hm : π k ∈ x'.1 ↔ k' ∈ x'.1 := (hx k).trans h
    have fix : permKSet (Equiv.swap (π k) k') x' = x' := by
      refine Subtype.ext ?_
      ext b
      have : Equiv.swap (π k) k' (Equiv.swap (π k) k' b) = b := Equiv.swap_apply_self _ _ _
      rw [← this, mem_permKSet, this]
      rcases eq_or_ne b (π k) with rfl | h1
      · rw [Equiv.swap_apply_left]; exact hm.symm
      rcases eq_or_ne b k' with rfl | h2
      · rw [Equiv.swap_apply_right]; exact hm
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [← inv π x k, e, ← inv (Equiv.swap (π k) k') x' (π k), fix, Equiv.swap_apply_left]
  let α : ℝ := if h : ∃ p : KSet n r × Fin n, p.2 ∈ p.1.1 then c h.choose.1 h.choose.2 else 0
  let β : ℝ := if h : ∃ p : KSet n r × Fin n, p.2 ∉ p.1.1 then c h.choose.1 h.choose.2 else 0
  have hc : ∀ x k, c x k = if k ∈ x.1 then α else β := by
    intro x k
    split_ifs with hk
    · have h : ∃ p : KSet n r × Fin n, p.2 ∈ p.1.1 := ⟨(x, k), hk⟩
      simp only [α, dif_pos h]
      exact same _ _ _ _ (iff_of_true hk h.choose_spec)
    · have h : ∃ p : KSet n r × Fin n, p.2 ∉ p.1.1 := ⟨(x, k), hk⟩
      simp only [β, dif_pos h]
      exact same _ _ _ _ (iff_of_false hk h.choose_spec)
  refine ⟨α - β, fun φ hφ => ?_⟩
  let ψ : Fin n → ℝ := fun k => φ ⟨{k}, card_singleton k⟩
  have one : ∀ F : KSet n 1 → ℝ, ∑ z, F z = ∑ k, F ⟨{k}, card_singleton k⟩ := by
    intro F
    symm
    refine Fintype.sum_bijective (fun k => (⟨{k}, card_singleton k⟩ : KSet n 1)) ⟨?_, ?_⟩ _ _
      fun _ => rfl
    · intro i k h
      exact singleton_injective (congrArg Subtype.val h)
    · intro z
      obtain ⟨i, hi⟩ := card_eq_one.1 z.2
      exact ⟨i, Subtype.ext hi.symm⟩
  have hψ : ∑ k, ψ k = 0 := by
    have := hφ ∅ rfl
    simp only [empty_subset, filter_true] at this
    rwa [one] at this
  have hl : ∀ x : KSet n r, lift r φ x = ∑ k, if k ∈ x.1 then ψ k else 0 := by
    intro x
    simp only [lift, sum_filter]
    rw [one]
    simp only [singleton_subset_iff, ψ]
  funext x
  rw [hA]
  have : ∑ y, a (x.1 ∩ y.1).card * lift r φ y = ∑ k, ψ k * c x k := by
    simp only [hl, c, mul_sum, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  simp only [mulVec, dotProduct, interMatrix, of_apply, Pi.smul_apply, smul_eq_mul]
  rw [this, hl]
  have : ∀ k, ψ k * c x k = (α - β) * (if k ∈ x.1 then ψ k else 0) + β * ψ k := by
    intro k
    rw [hc]
    split_ifs <;> ring
  simp only [this]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hψ, mul_zero, add_zero]

/-- The number of `r`-sets containing `s`. -/
private lemma card_supset (s : Finset (Fin n)) (hs : s.card ≤ r) :
    (univ.filter fun x : KSet n r => s ⊆ x.1).card = (n - s.card).choose (r - s.card) := by
  have h : (univ.filter fun x : KSet n r => s ⊆ x.1).card = (sᶜ.powersetCard (r - s.card)).card := by
    refine card_bij (fun x _ => x.1 \ s) (fun x hx => ?_) (fun x hx y hy e => ?_) (fun t ht => ?_)
    · rw [mem_powersetCard, card_sdiff_of_subset (mem_filter.1 hx).2, x.2]
      exact ⟨fun b hb => mem_compl.2 (mem_sdiff.1 hb).2, rfl⟩
    · refine Subtype.ext ?_
      rw [← sdiff_union_of_subset (mem_filter.1 hx).2, e,
        sdiff_union_of_subset (mem_filter.1 hy).2]
    · obtain ⟨ht, hc⟩ := mem_powersetCard.1 ht
      have d : Disjoint t s := disjoint_of_subset_left ht disjoint_compl_left
      refine ⟨⟨t ∪ s, by rw [card_union_of_disjoint d, hc]; omega⟩,
        mem_filter.2 ⟨mem_univ _, subset_union_right⟩, ?_⟩
      exact union_sdiff_cancel_right d
  rw [h, card_powersetCard, card_compl, Fintype.card_fin]

/-- A real matrix commuting with a magic unitary has its values respected. -/
private lemma loc_of_commute {V B : Type*} [Fintype V] [DecidableEq V] [CStarAlgebra B]
    {u : Matrix V V B} (hu : IsMagicUnitary u) (M : Matrix V V ℝ)
    (h : Commute u ((algebraMap ℝ B).mapMatrix M)) : Loc u (fun x z => M x z) := by
  intro x y z w hne
  have key : u x y * (u * (algebraMap ℝ B).mapMatrix M) x w * u z w
      = u x y * ((algebraMap ℝ B).mapMatrix M * u) x w * u z w := by rw [h.eq]
  have hL : u x y * (u * (algebraMap ℝ B).mapMatrix M) x w * u z w
      = M y w • (u x y * u z w) := by
    rw [mul_apply, mul_sum, sum_eq_single y]
    · rw [← mul_assoc (u x y), (hu.proj x y).isIdempotentElem.eq, RingHom.mapMatrix_apply,
        map_apply, ← Algebra.commutes, ← Algebra.smul_def, smul_mul_assoc]
    · intro b _ hb
      rw [← mul_assoc (u x y), hu.row_orth x hb.symm, zero_mul]
    · simp
  have hR : u x y * ((algebraMap ℝ B).mapMatrix M * u) x w * u z w
      = M x z • (u x y * u z w) := by
    rw [mul_apply, mul_sum, sum_mul, sum_eq_single z]
    · rw [RingHom.mapMatrix_apply, map_apply, mul_assoc, mul_assoc (algebraMap ℝ B (M x z)),
        (hu.proj z w).isIdempotentElem.eq, ← Algebra.smul_def, mul_smul_comm]
    · intro b _ hb
      rw [mul_assoc, mul_assoc ((algebraMap ℝ B).mapMatrix M x b), hu.col_orth w hb, mul_zero,
        mul_zero]
    · simp
  rw [hL, hR, ← sub_eq_zero, ← sub_smul] at key
  exact (smul_eq_zero.1 key).resolve_left (sub_ne_zero.2 hne.symm)

/-- **T3, T4.** Under the hypotheses of Theorem E, `u` respects intersection sizes. -/
theorem loc_inter_of_scheme {B : Type*} [CStarAlgebra B] (hr : 2 ≤ r) (hrn : r + 2 ≤ n)
    (G : SimpleGraph (KSet n r)) [DecidableRel G.Adj] (hG : IsSchemeGraph G) (θ : ℝ)
    (h1 : ∀ φ : KSet n 1 → ℝ, IsHarmonic φ → G.adjMatrix ℝ *ᵥ lift r φ = θ • lift r φ)
    (hj : ∀ j, 2 ≤ j → j ≤ min r (n - r) → ∀ φ : KSet n j → ℝ, IsHarmonic φ → lift r φ ≠ 0 →
      G.adjMatrix ℝ *ᵥ lift r φ ≠ θ • lift r φ)
    {u : Matrix (KSet n r) (KSet n r) B} (hu : IsMagicUnitary u)
    (hcomm : Commute u ((algebraMap ℝ B).mapMatrix (G.adjMatrix ℝ))) :
    Loc u (fun x z => (x.1 ∩ z.1).card) := by
  classical
  obtain ⟨a, hA⟩ := hG.adjMatrix_eq
  simp only [hA] at h1 hj hcomm
  set A := interMatrix n r a with hAdef
  set N : ℝ := ((n - 2).choose (r - 1) : ℝ) with hN
  have hN0 : N ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set c : ℝ := (r : ℝ) ^ 2 / n with hc
  set M := interMatrix n r (fun k => (k : ℝ)) with hM
  set J : Matrix (KSet n r) (KSet n r) ℝ := Matrix.of fun _ _ => 1 with hJ
  set P : Matrix (KSet n r) (KSet n r) ℝ := N⁻¹ • (M - c • J) with hP
  have P_apply : ∀ x y, P x y = N⁻¹ * (((x.1 ∩ y.1).card : ℝ) - c) := by
    intro x y
    simp [hP, hM, hJ, interMatrix]
  have Psymm : ∀ x y, P x y = P y x := fun x y => by rw [P_apply, P_apply, inter_comm]
  -- the point functions
  let φ : Fin n → KSet n 1 → ℝ := fun k z => (if k ∈ z.1 then 1 else 0) - 1 / n
  have one : ∀ (F : Fin n → ℝ) (s : Finset (Fin n)),
      ∑ z : KSet n 1 with z.1 ⊆ s, ∑ k ∈ z.1, F k = ∑ k ∈ s, F k := by
    intro F s
    symm
    refine sum_bij (fun k _ => (⟨{k}, card_singleton k⟩ : KSet n 1))
      (fun k hk => ?_) (fun i _ k _ h => ?_) (fun z hz => ?_) (fun k _ => ?_)
    · simpa using hk
    · exact singleton_injective (congrArg Subtype.val h)
    · obtain ⟨i, hi⟩ := card_eq_one.1 z.2
      refine ⟨i, ?_, Subtype.ext hi.symm⟩
      exact (mem_filter.1 hz).2 (hi ▸ mem_singleton_self i)
    · simp
  have hφ1 : ∀ (k : Fin n) (s : Finset (Fin n)),
      ∑ z : KSet n 1 with z.1 ⊆ s, φ k z = (if k ∈ s then 1 else 0) - s.card / n := by
    intro k s
    have e : ∀ z : KSet n 1, φ k z = ∑ i ∈ z.1, ((if k = i then 1 else 0) - 1 / (n : ℝ)) := by
      intro z
      obtain ⟨i, hi⟩ := card_eq_one.1 z.2
      simp [φ, hi]
    simp only [e]
    rw [one, sum_sub_distrib, sum_ite_eq, sum_const, nsmul_eq_mul, mul_one_div]
  have harm : ∀ k, IsHarmonic (φ k) := by
    intro k w hw
    have hw0 : w = ∅ := card_eq_zero.1 (by omega)
    have := hφ1 k univ
    simp only [subset_univ, filter_true, mem_univ, if_true, card_univ, Fintype.card_fin,
      div_self hn0, sub_self] at this
    simpa only [hw0, empty_subset, filter_true] using this
  have Pcol : ∀ y : KSet n r, (fun x => P x y) = N⁻¹ • ∑ k ∈ y.1, lift r (φ k) := by
    intro y
    funext x
    rw [P_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    congr 1
    simp only [lift, hφ1, x.2]
    rw [sum_sub_distrib, sum_ite_mem, sum_const, sum_const, y.2, inter_comm, hc]
    simp only [nsmul_eq_mul, mul_one]
    ring
  have AP : A * P = θ • P := by
    ext x y
    have : A *ᵥ (fun x => P x y) = θ • fun x => P x y := by
      rw [Pcol, mulVec_smul, mulVec_sum, smul_comm θ, smul_sum (r := θ)]
      exact congrArg _ (sum_congr rfl fun k _ => h1 _ (harm k))
    exact congrFun this x
  -- counting
  have hsum : ∀ (s : Finset (Fin n)) (F : KSet n r → ℝ),
      (∀ x, F x = ((s ∩ x.1).card : ℝ)) → ∀ t : Finset (KSet n r),
      ∑ x ∈ t, F x = ∑ k ∈ s, ((t.filter fun x => k ∈ x.1).card : ℝ) := by
    intro s F hF t
    have : ∀ k, ((t.filter fun x => k ∈ x.1).card : ℝ) = ∑ x ∈ t, if k ∈ x.1 then 1 else 0 :=
      fun k => by rw [sum_boole]
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [hF, sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
  have card1 : ∀ k : Fin n, ((univ.filter fun x : KSet n r => k ∈ x.1).card : ℝ)
      = (n - 1).choose (r - 1) := by
    intro k
    have := card_supset (n := n) (r := r) {k} (by rw [card_singleton]; omega)
    simp only [singleton_subset_iff, card_singleton] at this
    rw [this]
  have card2 : ∀ i k : Fin n, i ≠ k →
      ((univ.filter fun x : KSet n r => i ∈ x.1 ∧ k ∈ x.1).card : ℝ)
      = (n - 2).choose (r - 2) := by
    intro i k hik
    have := card_supset (n := n) (r := r) {i, k} (by rw [card_pair hik]; omega)
    simp only [insert_subset_iff, singleton_subset_iff, card_pair hik] at this
    rw [this]
  have pascal : ((n - 1).choose (r - 1) : ℝ) = N + (n - 2).choose (r - 2) := by
    have e1 : n - 1 = (n - 2) + 1 := by omega
    have e2 : r - 1 = (r - 2) + 1 := by omega
    rw [hN, e1, e2, Nat.choose_succ_succ', Nat.cast_add, add_comm]
  have JP : J * P = 0 := by
    ext x y
    simp only [mul_apply, hJ, of_apply, one_mul, Matrix.zero_apply, P_apply]
    rw [← mul_sum, sum_sub_distrib,
      hsum y.1 _ (fun x => by rw [inter_comm]) univ]
    simp only [card1]
    rw [sum_const, sum_const, y.2, card_univ, Fintype.card_finset_len, Fintype.card_fin]
    have h := Nat.add_one_mul_choose_eq (n - 1) (r - 1)
    rw [show n - 1 + 1 = n by omega, show r - 1 + 1 = r by omega] at h
    have h' := congrArg (Nat.cast (R := ℝ)) h
    push_cast at h'
    have : (n.choose r : ℝ) * c = r * (n - 1).choose (r - 1) := by
      rw [hc]
      field_simp
      linear_combination -h'
    rw [nsmul_eq_mul, nsmul_eq_mul, this, sub_self, mul_zero]
  -- the kernel of `C`
  set C := (A - θ • 1) * (A - θ • 1) + J with hC
  have CP : C * P = 0 := by
    have : (A - θ • 1) * P = 0 := by
      rw [sub_mul, smul_mul, one_mul, AP, sub_self]
    rw [hC, add_mul, Matrix.mul_assoc, this, Matrix.mul_zero, JP, add_zero]
  have Asymm : Aᵀ = A := by
    ext x y
    simp only [transpose_apply, hAdef, interMatrix, of_apply, inter_comm]
  have ker : ∀ f, C *ᵥ f = 0 → (1 - P) *ᵥ f = 0 := by
    intro f hf
    set D := A - θ • 1 with hD
    have Dsymm : Dᵀ = D := by
      rw [hD, transpose_sub, transpose_smul, transpose_one, Asymm]
    have q : f ⬝ᵥ (C *ᵥ f) = (D *ᵥ f) ⬝ᵥ (D *ᵥ f) + (∑ x, f x) * ∑ x, f x := by
      rw [hC, add_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
        Dsymm]
      congr 1
      simp only [dotProduct, mulVec, hJ, of_apply, one_mul, sum_mul]
    rw [hf, dotProduct_zero] at q
    have s1 : 0 ≤ (D *ᵥ f) ⬝ᵥ (D *ᵥ f) := sum_nonneg fun x _ => mul_self_nonneg _
    have s2 := mul_self_nonneg (∑ x, f x)
    have d0 : D *ᵥ f = 0 := by
      have h : (D *ᵥ f) ⬝ᵥ (D *ᵥ f) = 0 := by linarith
      exact funext fun x => mul_self_eq_zero.1
        ((sum_eq_zero_iff_of_nonneg fun z _ => mul_self_nonneg _).1 h x (mem_univ _))
    have f0 : ∑ x, f x = 0 := mul_self_eq_zero.1 (by linarith)
    have Af : A *ᵥ f = θ • f := by
      rwa [hD, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at d0
    have APf : A *ᵥ (P *ᵥ f) = θ • (P *ᵥ f) := by
      rw [mulVec_mulVec, AP, smul_mulVec]
    have marg : ∀ i : Fin n, ∑ x with i ∈ x.1, (P *ᵥ f) x = ∑ x with i ∈ x.1, f x := by
      intro i
      set F : Fin n → ℝ := fun k => ∑ y with k ∈ y.1, f y with hF
      have incl : ∀ (s : Finset (Fin n)),
          ∑ y : KSet n r, ((s ∩ y.1).card : ℝ) * f y = ∑ k ∈ s, F k := by
        intro s
        simp only [hF, sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [sum_ite_mem, sum_const, nsmul_eq_mul]
      have Pf : ∀ x : KSet n r, (P *ᵥ f) x = N⁻¹ * ∑ k ∈ x.1, F k := by
        intro x
        simp only [mulVec, dotProduct, P_apply, mul_assoc, sub_mul]
        rw [← mul_sum, sum_sub_distrib, ← mul_sum, f0, mul_zero, sub_zero, incl]
      have Fsum : ∑ k, F k = 0 := by
        rw [← incl]
        simp only [univ_inter]
        have : ∀ y : KSet n r, (y.1.card : ℝ) * f y = r * f y := fun y => by rw [y.2]
        simp only [this]
        rw [← mul_sum, f0, mul_zero]
      have inner : ∑ x : KSet n r with i ∈ x.1, ∑ k ∈ x.1, F k = N * F i := by
        have e : ∀ k, ∑ x : KSet n r with i ∈ x.1, (if k ∈ x.1 then F k else 0)
            = ((n - 2).choose (r - 2) : ℝ) * F k + (if k = i then N * F i else 0) := by
          intro k
          rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul]
          by_cases e : k = i
          · subst e
            simp only [and_self, if_true, card1, pascal]
            ring
          · rw [card2 i k (Ne.symm e), if_neg e, add_zero]
        have e2 : ∀ x : KSet n r, ∑ k ∈ x.1, F k = ∑ k, if k ∈ x.1 then F k else 0 := fun x => by
          rw [sum_ite_mem, univ_inter]
        simp only [e2]
        rw [sum_comm]
        simp only [e]
        rw [sum_add_distrib, ← mul_sum, Fsum, mul_zero, zero_add, sum_ite_eq' univ i,
          if_pos (mem_univ _)]
      simp only [Pf]
      rw [← mul_sum, inner, inv_mul_cancel_left₀ hN0]
    have sum0 : ∑ x, (f - P *ᵥ f) x = 0 := by
      have total : ∀ g : KSet n r → ℝ, ∑ i : Fin n, ∑ x with i ∈ x.1, g x = r * ∑ x, g x := by
        intro g
        simp only [sum_filter]
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_ite_mem, univ_inter, sum_const, x.2, nsmul_eq_mul]
      have h := total (f - P *ᵥ f)
      simp only [Pi.sub_apply, sum_sub_distrib (s := univ.filter _), marg, sub_self,
        sum_const_zero] at h
      exact (mul_eq_zero.1 h.symm).resolve_left (Nat.cast_ne_zero.2 (by omega))
    have zero : f - P *ᵥ f = 0 := by
      refine eq_zero_of_marginals hj _ ?_ sum0 fun i => ?_
      · rw [← hAdef, mulVec_sub, Af, APf, smul_sub]
      · simp only [Pi.sub_apply, sum_sub_distrib, marg, sub_self]
    rw [sub_mulVec, one_mulVec, zero]
  obtain ⟨K, hK⟩ : ∃ K : Matrix (KSet n r) (KSet n r) ℝ, K * C = 1 - P := by
    have hk : LinearMap.ker C.mulVecLin ≤ LinearMap.ker (1 - P).mulVecLin := fun f hf => by
      rw [LinearMap.mem_ker, mulVecLin_apply] at hf ⊢
      exact ker f hf
    obtain ⟨g, hg⟩ := LinearMap.exists_extend
      ((LinearMap.ker C.mulVecLin).liftQ (1 - P).mulVecLin hk ∘ₗ
        C.mulVecLin.quotKerEquivRange.symm.toLinearMap)
    have : g ∘ₗ C.mulVecLin = (1 - P).mulVecLin := by
      refine LinearMap.ext fun f => ?_
      have := LinearMap.congr_fun hg ⟨C.mulVecLin f, LinearMap.mem_range_self _ f⟩
      have e : C.mulVecLin.quotKerEquivRange.symm
          ⟨C.mulVecLin f, LinearMap.mem_range_self _ f⟩ = Submodule.Quotient.mk f := by
        rw [LinearEquiv.symm_apply_eq]
        exact Subtype.ext (C.mulVecLin.quotKerEquivRange_apply_mk f).symm
      simpa only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe, e,
        Submodule.liftQ_apply] using this
    refine ⟨LinearMap.toMatrix' g, ?_⟩
    have := congrArg LinearMap.toMatrix' this
    rwa [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply', ← Matrix.toLin'_apply',
      LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin'] at this
  -- over `B`
  set m := (algebraMap ℝ B).mapMatrix (m := KSet n r) with hm
  have mscalar : ∀ (t : ℝ) (v : Matrix (KSet n r) (KSet n r) B), Commute v (m (t • 1)) := by
    intro t v
    have e : m (t • 1) = Matrix.scalar (KSet n r) (algebraMap ℝ B t) := by
      ext x y
      simp only [hm, RingHom.mapMatrix_apply, map_apply, Matrix.smul_apply, one_apply,
        scalar_apply, diagonal_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, apply_ite
          (algebraMap ℝ B), map_zero]
    rw [e]
    exact (Matrix.scalar_commute _ (fun b => Algebra.commutes t b) v).symm
  have mapJ : ∀ v : Matrix (KSet n r) (KSet n r) B, IsMagicUnitary v → Commute v (m J) := by
    intro v hv
    ext x y
    simp only [mul_apply, hm, hJ, RingHom.mapMatrix_apply, map_apply, of_apply, map_one, mul_one,
      one_mul, hv.row_sum, hv.col_sum]
  have half : ∀ v : Matrix (KSet n r) (KSet n r) B, IsMagicUnitary v → Commute v (m A) →
      (1 - m P) * v * m P = 0 := by
    intro v hv hvA
    have hvD : Commute v (m (A - θ • 1)) := by
      rw [map_sub]
      exact hvA.sub_right (mscalar θ v)
    have hvC : Commute v (m C) := by
      rw [hC, map_add, map_mul]
      exact (hvD.mul_right hvD).add_right (mapJ v hv)
    have e : 1 - m P = m K * m C := by rw [← map_mul, hK, map_sub, map_one]
    rw [e, Matrix.mul_assoc (m K), ← hvC.eq, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, CP,
      map_zero, Matrix.mul_zero, Matrix.mul_zero]
  have hut : Commute u.transpose (m A) := by
    have e : ∀ x y, (u * m A) x y = (m A * u) x y := fun x y => by rw [hcomm.eq]
    have As : ∀ x y, A x y = A y x := fun x y => by
      conv_lhs => rw [← Asymm]
      rfl
    ext x y
    have := e y x
    simp only [mul_apply, hm, RingHom.mapMatrix_apply, map_apply, transpose_apply] at this ⊢
    calc ∑ z, u z x * algebraMap ℝ B (A z y)
        = ∑ z, algebraMap ℝ B (A y z) * u z x :=
          sum_congr rfl fun z _ => by rw [As, Algebra.commutes]
      _ = ∑ z, u y z * algebraMap ℝ B (A z x) := this.symm
      _ = ∑ z, algebraMap ℝ B (A x z) * u y z :=
          sum_congr rfl fun z _ => by rw [As, Algebra.commutes]
  have uP := half u hu hcomm
  have Pu : m P * u * (1 - m P) = 0 := by
    have Ps : (m P)ᴴ = m P := by
      ext x y
      simp only [conjTranspose_apply, hm, RingHom.mapMatrix_apply, map_apply,
        ← algebraMap_star_comm, star_trivial, Psymm x y]
    have us : (u.transpose)ᴴ = u := by
      ext x y
      exact (hu.proj x y).isSelfAdjoint.star_eq
    have := congrArg conjTranspose (half _ hu.transpose hut)
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, Ps, us,
      conjTranspose_zero, ← Matrix.mul_assoc] at this
  have comm : Commute u (m P) := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at uP
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at Pu
    exact uP.trans Pu.symm
  have hMP : M = N • P + c • J := by
    rw [hP, smul_inv_smul₀ hN0, sub_add_cancel]
  have msmul : ∀ (t : ℝ) (X : Matrix (KSet n r) (KSet n r) ℝ), m (t • X) = m (t • 1) * m X := by
    intro t X
    rw [← map_mul, Matrix.smul_mul, Matrix.one_mul]
  have hMc : Commute u (m M) := by
    rw [hMP, map_add, msmul N, msmul c]
    exact ((mscalar N u).mul_right comm).add_right ((mscalar c u).mul_right (mapJ u hu))
  have := loc_of_commute hu M hMc
  intro x y z w hne
  refine this x y z w fun e => hne ?_
  simpa [hM, interMatrix] using e

/-- **Theorem E.** A graph on the `r`-subsets, `2 ≤ r ≤ n - 2`, `5 ≤ n`, whose adjacency depends
only on the intersection size, and whose eigenvalue on degree one does not occur in any higher
degree, has no quantum symmetry. -/
theorem theorem_E {n r : ℕ} (hr : 2 ≤ r) (hrn : r + 2 ≤ n) (hn : 5 ≤ n)
    (G : SimpleGraph (KSet n r)) [DecidableRel G.Adj] (hG : IsSchemeGraph G) (θ : ℝ)
    (h1 : ∀ φ : KSet n 1 → ℝ, IsHarmonic φ → G.adjMatrix ℝ *ᵥ lift r φ = θ • lift r φ)
    (hj : ∀ j, 2 ≤ j → j ≤ min r (n - r) → ∀ φ : KSet n j → ℝ, IsHarmonic φ → lift r φ ≠ 0 →
      G.adjMatrix ℝ *ᵥ lift r φ ≠ θ • lift r φ) :
    ¬ HasQuantumSymmetry.{w} G := by
  classical
  rintro ⟨B, _, u, hu, hcomm, x, y, z, t, hne⟩
  refine hne (commute_of_loc_inter hr hrn hn hu ?_ x y z t)
  refine loc_inter_of_scheme hr hrn G hG θ h1 hj hu ?_
  have e : (algebraMap ℝ B).mapMatrix (G.adjMatrix ℝ) = G.adjMatrix B := by
    ext a b
    simp only [RingHom.mapMatrix_apply, map_apply, SimpleGraph.adjMatrix_apply,
      apply_ite (algebraMap ℝ B), map_one, map_zero]
  rw [e]
  show u * _ = _ * u
  convert hcomm <;> rfl

end JohnsonQuantum
