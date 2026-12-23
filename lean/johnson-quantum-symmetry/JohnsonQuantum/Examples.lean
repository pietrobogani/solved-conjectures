import JohnsonQuantum.Basic
import Mathlib.Analysis.CStarAlgebra.CStarMatrix

namespace JohnsonQuantum

universe w

open Finset
open scoped ComplexOrder

/-! ### Two noncommuting projections in `Type w` -/

private abbrev M2 := CStarMatrix (ULift.{w} (Fin 2)) (ULift.{w} (Fin 2)) ℂ

private def mat (f : Fin 2 → Fin 2 → ℂ) : M2.{w} :=
  CStarMatrix.ofMatrix (Matrix.of fun i j => f i.down j.down)

private lemma mat_mul (f g : Fin 2 → Fin 2 → ℂ) :
    mat.{w} f * mat g = mat fun i j => f i 0 * g 0 j + f i 1 * g 1 j := by
  ext i j
  rw [CStarMatrix.mul_apply, ← Equiv.ulift.symm.sum_comp, Fin.sum_univ_two]
  rfl

private lemma isStarProjection_mat (f : Fin 2 → Fin 2 → ℂ)
    (hi : ∀ i j, f i 0 * f 0 j + f i 1 * f 1 j = f i j) (hs : ∀ i j, star (f j i) = f i j) :
    IsStarProjection (mat.{w} f) where
  isIdempotentElem := by
    unfold IsIdempotentElem
    rw [mat_mul]
    exact congrArg mat (funext₂ hi)
  isSelfAdjoint := by
    unfold IsSelfAdjoint
    ext i j
    exact hs i.down j.down

private lemma exists_noncommuting_projections :
    ∃ p q : M2.{w}, IsStarProjection p ∧ IsStarProjection q ∧ ¬ Commute p q := by
  refine ⟨mat ![![1, 0], ![0, 0]], mat ![![1/2, 1/2], ![1/2, 1/2]],
    isStarProjection_mat _ ?_ ?_, isStarProjection_mat _ ?_ ?_, fun h => ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · unfold Commute SemiconjBy at h
    rw [mat_mul, mat_mul] at h
    have := congrArg (fun a : M2.{w} => a ⟨0⟩ ⟨1⟩) h
    simp [mat] at this

/-! ### G1. Two disjoint involutions -/

private def part {V B : Type*} [DecidableEq V] [Ring B] (s : V → V) (p : B) (x y : V) : B :=
  (if s x = y then p else 0) + (if x = y then 1 - p else 0)

private lemma isStarProjection_part {V B : Type*} [DecidableEq V] [CStarAlgebra B] (s : V → V)
    {p : B} (hp : IsStarProjection p) (x y : V) : IsStarProjection (part s p x y) := by
  unfold part
  split_ifs
  · rw [add_sub_cancel]; exact .one _
  · rwa [add_zero]
  · rw [zero_add]; exact hp.one_sub
  · rw [add_zero]; exact .zero _

private lemma sum_part_row {V B : Type*} [DecidableEq V] [Fintype V] [Ring B] (s : V → V)
    (p : B) (x : V) : ∑ y, part s p x y = 1 := by
  simp [part, sum_add_distrib]

private lemma sum_part_col {V B : Type*} [DecidableEq V] [Fintype V] [Ring B] {s : V → V}
    (hs : Function.Involutive s) (p : B) (y : V) : ∑ x, part s p x y = 1 := by
  have : ∀ x, s x = y ↔ x = s y := fun x =>
    ⟨fun h => h ▸ (hs x).symm, fun h => h ▸ hs y⟩
  simp [part, sum_add_distrib, this]

/-- **G1.** Two nontrivial involutive automorphisms with disjoint supports give quantum
symmetry. -/
theorem hasQuantumSymmetry_of_disjoint_involutions {V : Type*} [Fintype V] {G : SimpleGraph V}
    (σ τ : G ≃g G) (hσ : ∀ x, σ (σ x) = x) (hτ : ∀ x, τ (τ x) = x)
    (hσ1 : ∃ x, σ x ≠ x) (hτ1 : ∃ x, τ x ≠ x) (hd : ∀ x, σ x = x ∨ τ x = x) :
    HasQuantumSymmetry.{w} G := by
  classical
  obtain ⟨p, q, hp, hq, hpq⟩ := exists_noncommuting_projections.{w}
  let u : Matrix V V M2.{w} :=
    Matrix.of fun x y => if σ x = x then part τ q x y else part σ p x y
  have hue : ∀ x y, u x y = if σ x = x then part τ q x y else part σ p x y := fun _ _ => rfl
  have hcolσ : ∀ y, σ y ≠ y → ∀ x, u x y = part σ p x y := by
    intro y hy x
    by_cases hx : σ x = x
    · have hxy : x ≠ y := fun e => hy (e ▸ hx)
      have htxy : τ x ≠ y := by
        intro e
        have hτy : τ y = y := (hd y).resolve_left hy
        exact hxy (by rw [← hτ x, e, hτy])
      simp [hue, part, hx, hxy, htxy]
    · simp [hue, hx]
  have hcolτ : ∀ y, σ y = y → ∀ x, u x y = part τ q x y := by
    intro y hy x
    by_cases hx : σ x = x
    · simp [hue, hx]
    · have hxy : x ≠ y := fun e => hx (e.symm ▸ hy)
      have hsxy : σ x ≠ y := fun e => hxy (by rw [← hσ x, e, hy])
      have hτx : τ x = x := (hd x).resolve_left hx
      simp [hue, part, hx, hxy, hsxy, hτx]
  refine ⟨M2.{w}, inferInstance, u, ⟨fun x y => ?_, fun x => ?_, fun y => ?_⟩, ?_, ?_⟩
  · rw [hue]
    split_ifs
    exacts [isStarProjection_part _ hq _ _, isStarProjection_part _ hp _ _]
  · simp only [hue]
    split_ifs <;> exact sum_part_row _ _ _
  · by_cases hy : σ y = y
    · simp only [hcolτ y hy]; exact sum_part_col hτ _ _
    · simp only [hcolσ y hy]; exact sum_part_col hσ _ _
  · ext1 x w
    -- the two sides of `u * A = A * u` at `(x, w)`
    have hrow : ∀ (s : V → V) (r : M2.{w}),
        ∑ y, part s r x y * (if G.Adj y w then 1 else 0)
          = (if G.Adj (s x) w then r else 0) + (if G.Adj x w then 1 - r else 0) := by
      intro s r
      have e : ∀ y, part s r x y * (if G.Adj y w then 1 else 0)
          = (if s x = y then (if G.Adj y w then r else 0) else 0)
            + (if x = y then (if G.Adj y w then 1 - r else 0) else 0) := fun y => by
        unfold part
        split_ifs <;> simp
      simp only [e, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
    have hcol : ∀ (s : V → V) (r : M2.{w}), Function.Involutive s →
        ∑ z, (if G.Adj x z then 1 else 0) * part s r z w
          = (if G.Adj x (s w) then r else 0) + (if G.Adj x w then 1 - r else 0) := by
      intro s r hs
      have e : ∀ z, (if G.Adj x z then 1 else 0) * part s r z w
          = (if z = s w then (if G.Adj x z then r else 0) else 0)
            + (if z = w then (if G.Adj x z then 1 - r else 0) else 0) := fun z => by
        have h : s z = w ↔ z = s w := ⟨fun h => h ▸ (hs z).symm, fun h => h ▸ hs w⟩
        unfold part
        rw [if_congr h rfl rfl]
        split_ifs <;> simp
      simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    have adjσ : ∀ a b, G.Adj (σ a) b ↔ G.Adj a (σ b) := fun a b => by
      conv_lhs => rw [← hσ b]
      exact σ.map_adj_iff
    have adjτ : ∀ a b, G.Adj (τ a) b ↔ G.Adj a (τ b) := fun a b => by
      conv_lhs => rw [← hτ b]
      exact τ.map_adj_iff
    have hL : (u * G.adjMatrix M2.{w}) x w
        = if σ x = x then (if G.Adj (τ x) w then q else 0) + (if G.Adj x w then 1 - q else 0)
          else (if G.Adj (σ x) w then p else 0) + (if G.Adj x w then 1 - p else 0) := by
      rw [Matrix.mul_apply]
      simp only [SimpleGraph.adjMatrix_apply, hue]
      by_cases hx : σ x = x
      · simp only [if_pos hx]; exact hrow _ _
      · simp only [if_neg hx]; exact hrow _ _
    have hR : (G.adjMatrix M2.{w} * u) x w
        = if σ w = w then (if G.Adj x (τ w) then q else 0) + (if G.Adj x w then 1 - q else 0)
          else (if G.Adj x (σ w) then p else 0) + (if G.Adj x w then 1 - p else 0) := by
      simp only [Matrix.mul_apply, SimpleGraph.adjMatrix_apply]
      by_cases hw : σ w = w
      · simp only [if_pos hw, hcolτ w hw]; rw [hcol τ q hτ]
      · simp only [if_neg hw, hcolσ w hw]; rw [hcol σ p hσ]
    have collapse : ∀ (r : M2.{w}) (c : Prop) [Decidable c],
        (if c then r else 0) + (if c then 1 - r else 0) = if c then 1 else 0 := by
      intro r c _
      split_ifs <;> simp
    rw [hL, hR]
    by_cases hx : σ x = x <;> by_cases hw : σ w = w
    · have : G.Adj (τ x) w ↔ G.Adj x (τ w) := adjτ x w
      simp only [if_pos hx, if_pos hw, this]
    · have hτw : τ w = w := (hd w).resolve_left hw
      have h1 : G.Adj (τ x) w ↔ G.Adj x w := by rw [adjτ, hτw]
      have h2 : G.Adj x (σ w) ↔ G.Adj x w := by rw [← adjσ, hx]
      simp only [if_pos hx, if_neg hw, h1, h2, collapse]
    · have hτx : τ x = x := (hd x).resolve_left hx
      have h1 : G.Adj x (τ w) ↔ G.Adj x w := by rw [← adjτ, hτx]
      have h2 : G.Adj (σ x) w ↔ G.Adj x w := by rw [adjσ, hw]
      simp only [if_neg hx, if_pos hw, h1, h2, collapse]
    · have : G.Adj (σ x) w ↔ G.Adj x (σ w) := adjσ x w
      simp only [if_neg hx, if_neg hw, this]
  · obtain ⟨a, ha⟩ := hσ1
    obtain ⟨b, hb⟩ := hτ1
    have hbσ : σ b = b := (hd b).resolve_right hb
    refine ⟨a, σ a, b, τ b, ?_⟩
    have h1 : u a (σ a) = p := by simp [hue, part, ha, Ne.symm ha]
    have h2 : u b (τ b) = q := by simp [hue, part, hbσ, Ne.symm hb]
    rwa [h1, h2]

/-! ### G2. `k = 1` or `k = n - 1` -/

private def permAut {n k : ℕ} (π : Equiv.Perm (Fin n)) : johnson n k ≃g johnson n k where
  toFun s := ⟨s.1.map π.toEmbedding, by rw [card_map, s.2]⟩
  invFun s := ⟨s.1.map π.symm.toEmbedding, by rw [card_map, s.2]⟩
  left_inv s := Subtype.ext (by ext a; simp)
  right_inv s := Subtype.ext (by ext a; simp)
  map_rel_iff' {s t} := by
    change (s.1.map π.toEmbedding ∩ t.1.map π.toEmbedding).card + 1 = k ↔ (s.1 ∩ t.1).card + 1 = k
    rw [← map_inter, card_map]

private lemma map_swap_eq_self_iff {n : ℕ} (a b : Fin n) (s : Finset (Fin n)) :
    s.map (Equiv.swap a b).toEmbedding = s ↔ (a ∈ s ↔ b ∈ s) := by
  simp only [Finset.ext_iff, mem_map_equiv, Equiv.symm_swap]
  constructor
  · intro h
    simpa using (h a).symm
  · intro h c
    rcases eq_or_ne c a with rfl | hca
    · simpa using h.symm
    rcases eq_or_ne c b with rfl | hcb
    · simpa using h
    rw [Equiv.swap_apply_of_ne_of_ne hca hcb]

private lemma permAut_swap_eq_self_iff {n k : ℕ} (a b : Fin n) (s : KSet n k) :
    permAut (Equiv.swap a b) s = s ↔ (a ∈ s.1 ↔ b ∈ s.1) := by
  rw [← map_swap_eq_self_iff]
  exact Subtype.ext_iff

private lemma permAut_swap_swap {n k : ℕ} (a b : Fin n) (s : KSet n k) :
    permAut (Equiv.swap a b) (permAut (Equiv.swap a b) s) = s := by
  apply Subtype.ext
  ext c
  change c ∈ (s.1.map (Equiv.swap a b).toEmbedding).map (Equiv.swap a b).toEmbedding ↔ _
  simp [mem_map_equiv]

/-- **G2.** `J(n, 1)` and `J(n, n - 1)` have quantum symmetry for `n ≥ 4`. -/
theorem hasQuantumSymmetry_johnson_one {n k : ℕ} (hn : 4 ≤ n) (hk : k = 1 ∨ k + 1 = n) :
    HasQuantumSymmetry.{w} (johnson n k) := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  let d : Fin n := ⟨3, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hcd : c ≠ d := by simp [c, d, Fin.ext_iff]
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  have had : a ≠ d := by simp [a, d, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  have hbd : b ≠ d := by simp [b, d, Fin.ext_iff]
  have moved : ∀ x y : Fin n, x ≠ y → ∃ s : KSet n k, permAut (Equiv.swap x y) s ≠ s := by
    intro x y hxy
    rcases hk with rfl | hk
    · refine ⟨⟨{x}, card_singleton _⟩, fun h => ?_⟩
      rw [permAut_swap_eq_self_iff] at h
      simp [hxy.symm] at h
    · have hc : (univ.erase y).card = k := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        omega
      refine ⟨⟨univ.erase y, hc⟩, fun h => ?_⟩
      rw [permAut_swap_eq_self_iff] at h
      simp [hxy] at h
  refine hasQuantumSymmetry_of_disjoint_involutions (permAut (Equiv.swap a b))
    (permAut (Equiv.swap c d)) (permAut_swap_swap a b) (permAut_swap_swap c d)
    (moved a b hab) (moved c d hcd) fun s => ?_
  rw [permAut_swap_eq_self_iff, permAut_swap_eq_self_iff]
  rcases hk with rfl | hk
  · obtain ⟨e, he⟩ := card_eq_one.1 s.2
    simp only [he, mem_singleton]
    by_cases h1 : a = e
    · subst h1; right; simp [hac.symm, had.symm]
    by_cases h2 : b = e
    · subst h2; right; simp [hbc.symm, hbd.symm]
    left; simp [h1, h2]
  · have : (univ \ s.1).card = 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, s.2]; omega
    obtain ⟨e, he⟩ := card_eq_one.1 this
    have hm : ∀ z, z ∈ s.1 ↔ z ≠ e := by
      intro z
      have := Finset.ext_iff.1 he z
      simp only [mem_sdiff, mem_univ, true_and, mem_singleton] at this
      rw [ne_eq, ← this, not_not]
    simp only [hm]
    by_cases h1 : a = e
    · subst h1; right; simp [hac.symm, had.symm]
    by_cases h2 : b = e
    · subst h2; right; simp [hbc.symm, hbd.symm]
    left; simp [h1, h2]

/-! ### G3. The octahedron `J(4, 2)` -/

private def pair (a b : Fin 4) (h : ({a, b} : Finset (Fin 4)).card = 2 := by decide) :
    KSet 4 2 := ⟨{a, b}, h⟩

private def octAut (A C : KSet 4 2)
    (h : ∀ x y : KSet 4 2, (johnson 4 2).Adj (Equiv.swap A C x) (Equiv.swap A C y)
      ↔ (johnson 4 2).Adj x y) : johnson 4 2 ≃g johnson 4 2 :=
  ⟨Equiv.swap A C, fun {x y} => h x y⟩

/-- **G3.** The octahedron `J(4, 2)` has quantum symmetry. -/
theorem hasQuantumSymmetry_johnson_four_two : HasQuantumSymmetry.{w} (johnson 4 2) := by
  have h1 : ∀ x y : KSet 4 2,
      (johnson 4 2).Adj (Equiv.swap (pair 0 1) (pair 2 3) x) (Equiv.swap (pair 0 1) (pair 2 3) y)
        ↔ (johnson 4 2).Adj x y := by
    unfold johnson pair; decide
  have h2 : ∀ x y : KSet 4 2,
      (johnson 4 2).Adj (Equiv.swap (pair 0 2) (pair 1 3) x) (Equiv.swap (pair 0 2) (pair 1 3) y)
        ↔ (johnson 4 2).Adj x y := by
    unfold johnson pair; decide
  have h3 : Equiv.swap (pair 0 1) (pair 2 3) (pair 0 1) ≠ pair 0 1 := by unfold pair; decide
  have h4 : Equiv.swap (pair 0 2) (pair 1 3) (pair 0 2) ≠ pair 0 2 := by unfold pair; decide
  have h5 : ∀ x : KSet 4 2, Equiv.swap (pair 0 1) (pair 2 3) x = x
      ∨ Equiv.swap (pair 0 2) (pair 1 3) x = x := by
    unfold pair; decide
  exact hasQuantumSymmetry_of_disjoint_involutions (octAut _ _ h1) (octAut _ _ h2)
    (Equiv.swap_apply_self _ _) (Equiv.swap_apply_self _ _) ⟨pair 0 1, h3⟩ ⟨pair 0 2, h4⟩ h5

end JohnsonQuantum
