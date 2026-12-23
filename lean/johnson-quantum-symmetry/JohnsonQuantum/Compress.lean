import JohnsonQuantum.Distance

namespace JohnsonQuantum

open Finset Matrix

variable {B : Type*} [CStarAlgebra B] {n r : ℕ}

/-- `w` is the `n × n` compression of a matrix `u` indexed by `r`-sets. -/
structure IsCompression {n r : ℕ} (u : Matrix (KSet n r) (KSet n r) B)
    (w : Matrix (Fin n) (Fin n) B) : Prop where
  sa : ∀ i j, IsSelfAdjoint (w i j)
  row_sum : ∀ i, ∑ j, w i j = 1
  col_sum : ∀ j, ∑ i, w i j = 1
  left : ∀ y j, ∑ x with j ∈ x.1, u y x = ∑ i ∈ y.1, w i j
  right : ∀ x i, ∑ y with i ∈ y.1, u y x = ∑ j ∈ x.1, w i j

theorem IsCompression.transpose {u : Matrix (KSet n r) (KSet n r) B}
    {w : Matrix (Fin n) (Fin n) B} (h : IsCompression u w) : IsCompression uᵀ wᵀ where
  sa i j := h.sa j i
  row_sum := h.col_sum
  col_sum := h.row_sum
  left y j := h.right y j
  right x i := h.left x i

private lemma card_filter_mem_powersetCard {T : Finset (Fin n)} {j : Fin n} (hj : j ∉ T)
    (hr : 1 ≤ r) :
    (((insert j T).powersetCard r).filter (j ∈ ·)).card = T.card.choose (r - 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hout : ∀ t ∈ T.powersetCard (s + 1), j ∉ t := fun t ht h =>
    hj ((mem_powersetCard.1 ht).1 h)
  have hin : ∀ t ∈ T.powersetCard s, j ∉ t := fun t ht h => hj ((mem_powersetCard.1 ht).1 h)
  rw [powersetCard_succ_insert hj, filter_union, filter_false_of_mem hout, empty_union,
    filter_true_of_mem (fun x hx => by
      obtain ⟨a, -, rfl⟩ := mem_image.1 hx; exact mem_insert_self _ _), card_image_of_injOn, card_powersetCard, Nat.add_sub_cancel]
  intro a ha b hb e
  rw [← erase_insert (hin a ha), e, erase_insert (hin b hb)]

private lemma card_filter_kset (p : Finset (Fin n) → Prop) [DecidablePred p] :
    (univ.filter fun x : KSet n r => p x.1).card = ((univ.powersetCard r).filter p).card := by
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext s
  simp [and_comm]

/-- The number of `r`-sets through a point. -/
private lemma card_kset_one (hr : 1 ≤ r) (j : Fin n) :
    (univ.filter fun x : KSet n r => j ∈ x.1).card = (n - 1).choose (r - 1) := by
  rw [card_filter_kset (fun s => j ∈ s)]
  conv_lhs => rw [← insert_erase (mem_univ j)]
  rw [card_filter_mem_powersetCard (notMem_erase _ _) hr, card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin]

/-- The number of `r`-sets through one point and avoiding another. -/
private lemma card_kset_not (hr : 1 ≤ r) {j k : Fin n} (hjk : j ≠ k) :
    (univ.filter fun x : KSet n r => j ∈ x.1 ∧ k ∉ x.1).card = (n - 2).choose (r - 1) := by
  rw [card_filter_kset (fun s => j ∈ s ∧ k ∉ s)]
  have hj : j ∈ univ.erase k := mem_erase.2 ⟨hjk, mem_univ _⟩
  have e : (univ.powersetCard r).filter (fun s => j ∈ s ∧ k ∉ s)
      = ((insert j ((univ.erase k).erase j)).powersetCard r).filter (j ∈ ·) := by
    ext s
    simp only [insert_erase hj, mem_filter, mem_powersetCard, subset_erase, subset_univ,
      true_and]
    tauto
  rw [e, card_filter_mem_powersetCard (notMem_erase _ _) hr, card_erase_of_mem hj,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.sub_sub]

private lemma card_kset_two (hr : 1 ≤ r) {j k : Fin n} (hjk : j ≠ k) :
    ((univ.filter fun x : KSet n r => j ∈ x.1 ∧ k ∈ x.1).card : ℝ)
      = (n - 1).choose (r - 1) - (n - 2).choose (r - 1) := by
  have := card_filter_add_card_filter_not (s := univ.filter fun x : KSet n r => j ∈ x.1)
    (fun x => k ∈ x.1)
  rw [filter_filter, filter_filter, card_kset_not hr hjk, card_kset_one hr] at this
  rw [eq_sub_iff_add_eq]
  exact_mod_cast this

/-- Sum over the `r`-sets through `i`, on both sides. -/
private def big (u : Matrix (KSet n r) (KSet n r) B) (i j : Fin n) : B :=
  ∑ y with i ∈ y.1, ∑ x with j ∈ x.1, u y x

private noncomputable def compr (u : Matrix (KSet n r) (KSet n r) B) :
    Matrix (Fin n) (Fin n) B :=
  fun i j => ((n - 2).choose (r - 1) : ℝ)⁻¹ •
    (big u i j - (((n - 1).choose (r - 1) : ℝ) - (n - 2).choose (r - 1)) • (1 : B))

private lemma compr_transpose (u : Matrix (KSet n r) (KSet n r) B) :
    compr uᵀ = (compr u)ᵀ := by
  ext i j
  have : big uᵀ i j = big u j i := sum_comm
  simp only [compr, transpose_apply, this]

private lemma sum_sum_mem (z : Finset (Fin n)) (f : KSet n r → B) (s : Finset (KSet n r)) :
    ∑ k ∈ z, ∑ x ∈ s with k ∈ x.1, f x = ∑ x ∈ s, ((z ∩ x.1).card : ℝ) • f x := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_mem, sum_const, Nat.cast_smul_eq_nsmul]

private lemma compr_left {u : Matrix (KSet n r) (KSet n r) B} (hr : 1 ≤ r) (hrn : r + 1 ≤ n)
    (hu : IsMagicUnitary u) (hl : Loc u fun x z => (x.1 ∩ z.1).card) (y : KSet n r)
    (j : Fin n) : ∑ x with j ∈ x.1, u y x = ∑ i ∈ y.1, compr u i j := by
  set A : ℝ := (Nat.choose (n - 1) (r - 1) : ℝ) with hA
  set a : ℝ := (Nat.choose (n - 2) (r - 1) : ℝ) with ha
  have ha0 : a ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  set q : Fin n → B := fun k => ∑ x with k ∈ x.1, u y x with hq
  have hl' : Loc u (fun x z : KSet n r => ((x.1 ∩ z.1).card : ℝ)) := fun x y z w h =>
    hl x y z w fun e => h (by simp only at e ⊢; rw [e])
  have hqsum : ∑ k, q k = (r : ℝ) • (1 : B) := by
    rw [hq, sum_sum_mem univ (fun x => u y x), ← hu.row_sum y, smul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [univ_inter, x.2]
  have inter : ∀ x' : KSet n r, ∑ k ∈ x'.1, q k = ∑ i ∈ y.1, ∑ y' with i ∈ y'.1, u y' x' := by
    intro x'
    rw [hq, sum_sum_mem x'.1 (fun x => u y x), sum_sum_mem y.1 (fun y' => u y' x')]
    simp only [inter_comm x'.1]
    exact Loc.sum_eq hl' hu y x'
  have lhs : ∑ x' : KSet n r with j ∈ x'.1, ∑ k ∈ x'.1, q k = a • q j + ((r : ℝ) * (A - a)) • 1 := by
    have h1 : ∀ k, ∑ x' : KSet n r with j ∈ x'.1, (if k ∈ x'.1 then q k else 0)
        = (A - a) • q k + (if k = j then a • q k else 0) := by
      intro k
      rw [← sum_filter, filter_filter, sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
      by_cases e : k = j
      · subst e
        simp only [and_self, if_true, card_kset_one hr, ← hA]
        rw [← add_smul, sub_add_cancel]
      · rw [card_kset_two hr (Ne.symm e), if_neg e, add_zero]
    have h2 : ∀ x' : KSet n r, ∑ k ∈ x'.1, q k = ∑ k, if k ∈ x'.1 then q k else 0 := fun x' => by
      rw [sum_ite_mem, univ_inter]
    simp only [h2]
    rw [sum_comm]
    simp only [h1]
    rw [sum_add_distrib, ← smul_sum, hqsum, sum_ite_eq' univ j, if_pos (mem_univ _), smul_smul,
      add_comm, mul_comm (A - a)]
  have rhs : ∑ x' : KSet n r with j ∈ x'.1, ∑ i ∈ y.1, ∑ y' with i ∈ y'.1, u y' x'
      = ∑ i ∈ y.1, big u i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have key : a • q j + ((r : ℝ) * (A - a)) • (1 : B) = ∑ i ∈ y.1, big u i j := by
    rw [← lhs, ← rhs]
    exact sum_congr rfl fun x' _ => inter x'
  simp only [compr, ← hA, ← ha]
  rw [← smul_sum, sum_sub_distrib, sum_const, y.2, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← key,
    add_sub_cancel_right, inv_smul_smul₀ ha0]

private lemma compr_col_sum {u : Matrix (KSet n r) (KSet n r) B} (hr : 1 ≤ r) (hrn : r + 1 ≤ n)
    (hu : IsMagicUnitary u) (j : Fin n) : ∑ i, compr u i j = 1 := by
  set A : ℝ := (Nat.choose (n - 1) (r - 1) : ℝ) with hA
  set a : ℝ := (Nat.choose (n - 2) (r - 1) : ℝ) with ha
  have ha0 : a ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have hbig : ∑ i, big u i j = ((r : ℝ) * A) • (1 : B) := by
    unfold big
    rw [sum_sum_mem univ (fun y => ∑ x with j ∈ x.1, u y x)]
    have : ∀ y : KSet n r, ((univ ∩ y.1).card : ℝ) • ∑ x with j ∈ x.1, u y x
        = (r : ℝ) • ∑ x with j ∈ x.1, u y x := fun y => by rw [univ_inter, y.2]
    simp only [this]
    rw [← smul_sum, show (∑ y, ∑ x with j ∈ x.1, u y x) = ∑ x with j ∈ x.1, ∑ y, u y x from sum_comm]
    simp only [hu.col_sum]
    rw [sum_const, card_kset_one hr, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have count : a * ((n : ℝ) - 1) = A * ((n : ℝ) - r) := by
    have h := Nat.choose_mul_succ_eq (n - 2) (r - 1)
    have e1 : n - 2 + 1 = n - 1 := by omega
    have e2 : n - 1 - (r - 1) = n - r := by omega
    rw [e1, e2] at h
    have := congrArg (Nat.cast (R := ℝ)) h
    push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show r ≤ n by omega)] at this
    exact this
  simp only [compr, ← hA, ← ha]
  rw [← smul_sum, sum_sub_distrib, hbig, sum_const, card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← sub_smul, smul_smul]
  have : a⁻¹ * ((r : ℝ) * A - n * (A - a)) = 1 := by
    rw [inv_mul_eq_one₀ ha0]
    linear_combination -count
  rw [this, one_smul]

/-- **Part B.** A magic unitary respecting intersection sizes has a compression. -/
theorem exists_compression {u : Matrix (KSet n r) (KSet n r) B} (hr : 1 ≤ r) (hrn : r + 1 ≤ n)
    (hu : IsMagicUnitary u) (hl : Loc u fun x z => (x.1 ∩ z.1).card) :
    ∃ w, IsCompression u w := by
  have hrow : ∀ i, ∑ j, compr u i j = 1 := fun i => by
    have := compr_col_sum hr hrn hu.transpose i
    rwa [compr_transpose] at this
  refine ⟨compr u, ?_, hrow, compr_col_sum hr hrn hu, compr_left hr hrn hu hl, fun x i => ?_⟩
  · intro i j
    refine (IsSelfAdjoint.all _).smul (.sub ?_ ((IsSelfAdjoint.all _).smul (.one B)))
    exact isSelfAdjoint_sum _ fun y _ => isSelfAdjoint_sum _ fun x _ =>
      (hu.proj y x).isSelfAdjoint
  · have := compr_left hr hrn hu.transpose hl.transpose x i
    rwa [compr_transpose] at this

end JohnsonQuantum
