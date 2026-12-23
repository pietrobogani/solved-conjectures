import JohnsonQuantum.Basic

namespace JohnsonQuantum

open Finset Matrix

variable {n r j : ℕ}

/-- `φ` is harmonic of degree `j`: it sums to zero over the `j`-sets containing any `(j-1)`-set. -/
def IsHarmonic {n j : ℕ} (φ : KSet n j → ℝ) : Prop :=
  ∀ w : Finset (Fin n), w.card + 1 = j → ∑ z : KSet n j with w ⊆ z.1, φ z = 0

/-- The function `x ↦ ∑_{z ⊆ x} φ z` on `r`-sets. -/
def lift {n j : ℕ} (r : ℕ) (φ : KSet n j → ℝ) : KSet n r → ℝ :=
  fun x => ∑ z : KSet n j with z.1 ⊆ x.1, φ z

/-- The matrix `f (|x ∩ y|)` on `r`-sets. -/
def interMatrix (n r : ℕ) (f : ℕ → ℝ) : Matrix (KSet n r) (KSet n r) ℝ :=
  Matrix.of fun x y => f (x.1 ∩ y.1).card

/-- A harmonic function vanishes on sums over the supersets of any smaller set. -/
lemma IsHarmonic.sum_supset {φ : KSet n j → ℝ} (h : IsHarmonic φ) (T : Finset (Fin n))
    (hT : T.card < j) : ∑ z : KSet n j with T ⊆ z.1, φ z = 0 := by
  obtain ⟨d, hd⟩ : ∃ d, T.card + 1 + d = j := ⟨j - T.card - 1, by omega⟩
  clear hT
  induction d generalizing T with
  | zero => exact h T (by omega)
  | succ d ih =>
    have key : ∑ a ∈ univ \ T, ∑ z : KSet n j with insert a T ⊆ z.1, φ z
        = ((j - T.card : ℕ) : ℝ) * ∑ z : KSet n j with T ⊆ z.1, φ z := by
      rw [mul_sum]
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : T ⊆ z.1
      · have e : (univ \ T).filter (fun a => insert a T ⊆ z.1) = z.1 \ T := by
          ext a
          simp only [mem_filter, mem_sdiff, mem_univ, true_and, insert_subset_iff]
          tauto
        rw [if_pos hz, ← sum_filter, e, sum_const, card_sdiff_of_subset hz, z.2, nsmul_eq_mul]
      · rw [if_neg hz]
        exact sum_eq_zero fun a _ => if_neg fun h => hz ((subset_insert a T).trans h)
    have h0 : ∑ a ∈ univ \ T, ∑ z : KSet n j with insert a T ⊆ z.1, φ z = 0 := by
      refine sum_eq_zero fun a ha => ih _ ?_
      rw [card_insert_of_notMem (mem_sdiff.1 ha).2]; omega
    rw [h0] at key
    exact (mul_eq_zero.1 key.symm).resolve_left (Nat.cast_ne_zero.2 (by omega))

theorem lift_eq_zero {n j r : ℕ} (hj : n < j + r) (φ : KSet n j → ℝ) (h : IsHarmonic φ) :
    lift r φ = 0 := by
  funext x
  have ind : ∀ z : KSet n j, (if z.1 ⊆ x.1 then φ z else 0)
      = ∑ T ∈ x.1ᶜ.powerset, (-1 : ℝ) ^ T.card * (if T ⊆ z.1 then φ z else 0) := by
    intro z
    have e : x.1ᶜ.powerset.filter (fun T => T ⊆ z.1) = (x.1ᶜ ∩ z.1).powerset := by
      ext T
      simp only [mem_filter, mem_powerset, subset_inter_iff]
    have e0 : x.1ᶜ ∩ z.1 = ∅ ↔ z.1 ⊆ x.1 := by
      simp only [eq_empty_iff_forall_notMem, mem_inter, mem_compl, subset_iff]
      exact ⟨fun h a ha => by_contra fun h' => h a ⟨h', ha⟩, fun h a ha => ha.1 (h ha.2)⟩
    have s : ∑ T ∈ (x.1ᶜ ∩ z.1).powerset, (-1 : ℝ) ^ T.card
        = if z.1 ⊆ x.1 then 1 else 0 := by
      have := congrArg (Int.cast (R := ℝ)) (sum_powerset_neg_one_pow_card (x := x.1ᶜ ∩ z.1))
      push_cast at this
      rw [this]
      simp only [e0]
    simp only [mul_ite, mul_zero]
    rw [← sum_filter, e, ← sum_mul, s, ite_mul, one_mul, zero_mul]
  show ∑ z : KSet n j with z.1 ⊆ x.1, φ z = 0
  rw [sum_filter]
  simp only [ind]
  rw [sum_comm]
  refine sum_eq_zero fun T hT => ?_
  have hTc : T.card < j := by
    have := card_le_card (mem_powerset.1 hT)
    rw [card_compl, Fintype.card_fin, x.2] at this
    have := x.1.card_le_univ
    rw [Fintype.card_fin, x.2] at this
    omega
  rw [← mul_sum, ← sum_filter, h.sum_supset T hTc, mul_zero]

/-- An involution of the ground set exchanging two `r`-sets. -/
lemma exists_swap (x z : KSet n r) : ∃ π : Equiv.Perm (Fin n),
    (∀ a, π (π a) = a) ∧ (∀ a, π a ∈ z.1 ↔ a ∈ x.1) := by
  have hc : (x.1 \ z.1).card = (z.1 \ x.1).card := card_sdiff_comm (by rw [x.2, z.2])
  let e := equivOfCardEq hc
  let f : Fin n → Fin n := fun a =>
    if h : a ∈ x.1 \ z.1 then (e ⟨a, h⟩).1
    else if h' : a ∈ z.1 \ x.1 then (e.symm ⟨a, h'⟩).1 else a
  have f1 : ∀ a (h : a ∈ x.1 \ z.1), f a = (e ⟨a, h⟩).1 := fun a h => dif_pos h
  have f2 : ∀ a (h : a ∈ z.1 \ x.1), f a = (e.symm ⟨a, h⟩).1 := fun a h => by
    have h1 : a ∉ x.1 \ z.1 := fun h1 => (mem_sdiff.1 h).2 (mem_sdiff.1 h1).1
    simp only [f, dif_neg h1, dif_pos h]
  have f3 : ∀ a, a ∉ x.1 \ z.1 → a ∉ z.1 \ x.1 → f a = a := fun a h1 h2 => by
    simp only [f, dif_neg h1, dif_neg h2]
  have inv : Function.Involutive f := by
    intro a
    by_cases h1 : a ∈ x.1 \ z.1
    · rw [f1 a h1, f2 _ (e ⟨a, h1⟩).2]
      simp
    by_cases h2 : a ∈ z.1 \ x.1
    · rw [f2 a h2, f1 _ (e.symm ⟨a, h2⟩).2]
      simp
    rw [f3 a h1 h2, f3 a h1 h2]
  refine ⟨inv.toPerm f, inv, fun a => ?_⟩
  show f a ∈ z.1 ↔ a ∈ x.1
  by_cases h1 : a ∈ x.1 \ z.1
  · rw [f1 a h1]
    exact iff_of_true (mem_sdiff.1 (e ⟨a, h1⟩).2).1 (mem_sdiff.1 h1).1
  by_cases h2 : a ∈ z.1 \ x.1
  · rw [f2 a h2]
    have := mem_sdiff.1 (e.symm ⟨a, h2⟩).2
    exact iff_of_false this.2 (mem_sdiff.1 h2).2
  rw [f3 a h1 h2]
  rw [mem_sdiff] at h1 h2
  tauto

/-- The action of a permutation of the ground set on `r`-sets. -/
def permKSet (π : Equiv.Perm (Fin n)) : KSet n r ≃ KSet n r :=
  π.finsetCongr.subtypeEquiv fun s => by simp

lemma card_permKSet_inter (π : Equiv.Perm (Fin n)) (x y : KSet n r) :
    ((permKSet π x).1 ∩ (permKSet π y).1).card = (x.1 ∩ y.1).card := by
  simp only [permKSet, Equiv.subtypeEquiv_apply, Equiv.finsetCongr_apply]
  rw [← map_inter, card_map]

lemma mem_permKSet (π : Equiv.Perm (Fin n)) (x : KSet n r) (a : Fin n) :
    π a ∈ (permKSet π x).1 ↔ a ∈ x.1 := by
  simp [permKSet]

/-- **T1.** Matrices depending only on the size of the intersection commute. -/
theorem interMatrix_comm (f g : ℕ → ℝ) :
    interMatrix n r f * interMatrix n r g = interMatrix n r g * interMatrix n r f := by
  ext x z
  obtain ⟨π, hπ, hxz⟩ := exists_swap x z
  have h1 : permKSet π x = z := by
    refine Subtype.ext ?_
    ext a
    rw [← hπ a, mem_permKSet, hxz]
  have h2 : permKSet π z = x := by
    rw [← h1]
    refine Subtype.ext ?_
    ext a
    rw [← hπ a, mem_permKSet, mem_permKSet, hπ]
  simp only [mul_apply, interMatrix, of_apply]
  refine Fintype.sum_equiv (permKSet π) _ _ fun y => ?_
  have e1 := card_permKSet_inter π x y
  have e2 := card_permKSet_inter π y z
  rw [h1] at e1
  rw [h2] at e2
  rw [inter_comm x.1 (permKSet π y).1, inter_comm (permKSet π y).1 z.1, e1, e2]
  exact mul_comm _ _

/-- **T2.** An eigenvector for `θ` with vanishing sum and vanishing point sums is zero, if no
nonzero lift of a harmonic function of degree `≥ 2` is an eigenvector for `θ`. -/
theorem eq_zero_of_marginals {a : ℕ → ℝ} {θ : ℝ}
    (hj : ∀ j, 2 ≤ j → j ≤ min r (n - r) → ∀ φ : KSet n j → ℝ, IsHarmonic φ → lift r φ ≠ 0 →
      interMatrix n r a *ᵥ lift r φ ≠ θ • lift r φ)
    (f : KSet n r → ℝ) (hf : interMatrix n r a *ᵥ f = θ • f) (h0 : ∑ x, f x = 0)
    (h1 : ∀ i : Fin n, ∑ x with i ∈ x.1, f x = 0) : f = 0 := by
  classical
  by_contra hne
  let g : (j : ℕ) → KSet n j → ℝ := fun j z => ∑ x : KSet n r with z.1 ⊆ x.1, f x
  have hex : ∃ j, g j ≠ 0 := by
    refine ⟨r, fun h => hne (funext fun z => ?_)⟩
    have := congrFun h z
    have e : univ.filter (fun x : KSet n r => z.1 ⊆ x.1) = {z} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => (Subtype.ext (eq_of_subset_of_card_le h (by rw [x.2, z.2]))).symm,
        fun h => h ▸ Subset.rfl⟩
    simpa only [g, e, sum_singleton, Pi.zero_apply] using this
  set j := Nat.find hex with hjdef
  have hgj : g j ≠ 0 := Nat.find_spec hex
  have hmin : ∀ i, i < j → g i = 0 := fun i hi => not_not.1 (Nat.find_min hex hi)
  have hjr : j ≤ r := by
    refine Nat.find_min' hex fun h => hne (funext fun z => ?_)
    have := congrFun h z
    have e : univ.filter (fun x : KSet n r => z.1 ⊆ x.1) = {z} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => (Subtype.ext (eq_of_subset_of_card_le h (by rw [x.2, z.2]))).symm,
        fun h => h ▸ Subset.rfl⟩
    simpa only [g, e, sum_singleton, Pi.zero_apply] using this
  have hj2 : 2 ≤ j := by
    by_contra hlt
    apply hgj
    funext z
    rcases (by omega : j = 0 ∨ j = 1) with e | e
    · have hz : z.1 = ∅ := card_eq_zero.1 (z.2.trans e)
      simp [g, hz, h0]
    · obtain ⟨i, hi⟩ := card_eq_one.1 (z.2.trans e)
      simp [g, hi, h1 i]
  have harm : IsHarmonic (g j) := by
    intro w hw
    have hw0 : g w.card ⟨w, rfl⟩ = 0 := congrFun (hmin w.card (by omega)) ⟨w, rfl⟩
    have count : ∀ x : KSet n r, (univ.filter fun z : KSet n j => w ⊆ z.1 ∧ z.1 ⊆ x.1).card
        = if w ⊆ x.1 then r - w.card else 0 := by
      intro x
      split_ifs with hwx
      · have : (univ.filter fun z : KSet n j => w ⊆ z.1 ∧ z.1 ⊆ x.1).card = (x.1 \ w).card := by
          symm
          refine card_bij (fun b hb => ⟨insert b w, ?_⟩) (fun b hb => ?_) (fun b hb c hc e => ?_)
            (fun z hz => ?_)
          · rw [card_insert_of_notMem (mem_sdiff.1 hb).2, hw]
          · rw [mem_filter]
            exact ⟨mem_univ _, subset_insert _ _, insert_subset (mem_sdiff.1 hb).1 hwx⟩
          · have : b ∈ insert c w := by
              rw [← show insert b w = insert c w from congrArg Subtype.val e]
              exact mem_insert_self _ _
            exact (mem_insert.1 this).resolve_right (mem_sdiff.1 hb).2
          · obtain ⟨-, hwz, hzx⟩ := mem_filter.1 hz
            have : (z.1 \ w).card = 1 := by
              rw [card_sdiff_of_subset hwz, z.2]; omega
            obtain ⟨b, hb⟩ := card_eq_one.1 this
            have hb' : b ∈ z.1 \ w := hb ▸ mem_singleton_self b
            rw [mem_sdiff] at hb'
            refine ⟨b, mem_sdiff.2 ⟨hzx hb'.1, hb'.2⟩, Subtype.ext ?_⟩
            show insert b w = z.1
            rw [insert_eq, ← hb, sdiff_union_of_subset hwz]
        rw [this, card_sdiff_of_subset hwx, x.2]
      · rw [card_eq_zero, filter_eq_empty_iff]
        exact fun z _ h => hwx (h.1.trans h.2)
    have : ∑ z : KSet n j with w ⊆ z.1, g j z = ((r - w.card : ℕ) : ℝ) * g w.card ⟨w, rfl⟩ := by
      simp only [g]
      rw [mul_sum]
      simp only [sum_filter (s := (univ : Finset (KSet n r)))]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter, filter_filter, sum_const, count]
      split_ifs <;> simp [nsmul_eq_mul]
    rw [this, hw0, mul_zero]
  have hL : lift r (g j) = interMatrix n r (fun k => (k.choose j : ℝ)) *ᵥ f := by
    funext x
    have count : ∀ y : KSet n r, (univ.filter fun z : KSet n j => z.1 ⊆ x.1 ∧ z.1 ⊆ y.1).card
        = (x.1 ∩ y.1).card.choose j := by
      intro y
      rw [← card_powersetCard]
      refine card_bij (fun z _ => z.1) (fun z hz => ?_) (fun _ _ _ _ e => Subtype.ext e)
        (fun s hs => ?_)
      · exact mem_powersetCard.2 ⟨subset_inter (mem_filter.1 hz).2.1 (mem_filter.1 hz).2.2, z.2⟩
      · obtain ⟨hs, hc⟩ := mem_powersetCard.1 hs
        exact ⟨⟨s, hc⟩, mem_filter.2 ⟨mem_univ _, subset_inter_iff.1 hs⟩, rfl⟩
    simp only [lift, g, mulVec, dotProduct, interMatrix, of_apply]
    simp only [sum_filter (s := (univ : Finset (KSet n r)))]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_filter, filter_filter, sum_const, count, nsmul_eq_mul]
  have eig : interMatrix n r a *ᵥ lift r (g j) = θ • lift r (g j) := by
    rw [hL, mulVec_mulVec, interMatrix_comm, ← mulVec_mulVec, hf, mulVec_smul]
  have nz : lift r (g j) ≠ 0 := by
    intro h
    have : ∑ x, f x * lift r (g j) x = ∑ z, g j z * g j z := by
      show _ = ∑ z, (∑ x with z.1 ⊆ x.1, f x) * g j z
      simp only [lift, sum_filter, mul_sum, sum_mul, mul_ite, mul_zero, ite_mul, zero_mul]
      exact sum_comm
    simp only [h, Pi.zero_apply, mul_zero, sum_const_zero] at this
    refine hgj (funext fun z => ?_)
    exact mul_self_eq_zero.1
      ((sum_eq_zero_iff_of_nonneg fun z _ => mul_self_nonneg _).1 this.symm z (mem_univ _))
  have hjn : j ≤ n - r := by
    by_contra h
    exact nz (lift_eq_zero (by omega) _ harm)
  exact hj j hj2 (le_min hjr hjn) _ harm nz eig

end JohnsonQuantum
