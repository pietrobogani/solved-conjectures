import SA1.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Lean.Elab.Tactic.Omega

namespace SA1

namespace Count

private theorem residue_add (n : ℕ) (hn : 0 < n) (hd : n ∣ 900)
    (x y : ZMod 900) :
    (x - y).val % n + y.val % n = x.val % n ∨
      (x - y).val % n + y.val % n = x.val % n + n := by
  have hv : ((x - y).val + y.val) % 900 = x.val := by
    rw [← ZMod.val_add, sub_add_cancel]
  let a := (x - y).val % n + y.val % n
  have hm : a % n = x.val % n := by
    calc
      a % n = ((x - y).val + y.val) % n := (Nat.add_mod _ _ _).symm
      _ = (((x - y).val + y.val) % 900) % n :=
        (Nat.mod_mod_of_dvd _ hd).symm
      _ = x.val % n := congrArg (fun b : ℕ => b % n) hv
  have ha : a < 2 * n := by
    dsimp [a]
    have h₁ := Nat.mod_lt (x - y).val hn
    have h₂ := Nat.mod_lt y.val hn
    omega
  have hq : a / n < 2 := (Nat.div_lt_iff_lt_mul hn).2 ha
  have h := Nat.mod_add_div a n
  rw [hm] at h
  change a = x.val % n ∨ a = x.val % n + n
  have hcases : a / n = 0 ∨ a / n = 1 := by
    generalize a / n = q at hq ⊢
    omega
  rcases hcases with h₀ | h₁
  · left
    simpa [h₀] using h.symm
  · right
    simpa [h₁] using h.symm

private theorem diff_mod_zero (n : ℕ) (hn : 0 < n) (hd : n ∣ 900)
    (x y : ZMod 900) (he : x.val % n = y.val % n) :
    (x - y).val % n = 0 := by
  have hb := Nat.mod_lt (x - y).val hn
  rcases residue_add n hn hd x y with h | h <;> omega

private theorem mod_eq_of_diff_zero (n : ℕ) (hn : 0 < n) (hd : n ∣ 900)
    (x y : ZMod 900) (he : (x - y).val % n = 0) :
    x.val % n = y.val % n := by
  have hb := Nat.mod_lt y.val hn
  rcases residue_add n hn hd x y with h | h <;> omega

def label (x : ZMod 900) : ℕ × ℕ := (x.val % 2, x.val % 3)

def high (x : ZMod 900) : ℕ × ℕ := (x.val % 4 / 2, x.val % 9 / 3)

theorem label_ne_of_mod_five_ne (x y : ZMod 900)
    (h : ZeroE (x - y).val) (hw : x.val % 5 ≠ y.val % 5) :
    label x ≠ label y := by
  intro hl
  have h₂ := diff_mod_zero 2 (by decide) (by decide) x y (congrArg Prod.fst hl)
  have h₃ := diff_mod_zero 3 (by decide) (by decide) x y (congrArg Prod.snd hl)
  have h₅ : (x - y).val % 5 ≠ 0 := by
    intro hz
    exact hw (mod_eq_of_diff_zero 5 (by decide) (by decide) x y hz)
  unfold ZeroE at h
  omega

theorem high_ne_of_mod_five_eq (x y : ZMod 900)
    (h : ZeroF (x - y).val) (hw : x.val % 5 = y.val % 5) :
    high x ≠ high y := by
  intro hh
  have h₄ : x.val % 4 / 2 = y.val % 4 / 2 := congrArg Prod.fst hh
  have h₉ : x.val % 9 / 3 = y.val % 9 / 3 := congrArg Prod.snd hh
  unfold ZeroF at h
  rcases h with hd | ⟨hd, hn⟩ | hd
  · have hx := Nat.mod_add_div (x.val % 4) 2
    have hy := Nat.mod_add_div (y.val % 4) 2
    have hxb := Nat.mod_lt (x.val % 4) (by decide : 0 < 2)
    have hyb := Nat.mod_lt (y.val % 4) (by decide : 0 < 2)
    rcases residue_add 4 (by decide) (by decide) x y with hr | hr <;> omega
  · have hl := mod_eq_of_diff_zero 3 (by decide) (by decide) x y hd
    have hx := Nat.mod_add_div (x.val % 9) 3
    have hy := Nat.mod_add_div (y.val % 9) 3
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] at hx hy
    have he : x.val % 9 = y.val % 9 := by omega
    exact hn (diff_mod_zero 9 (by decide) (by decide) x y he)
  · exact hd (diff_mod_zero 5 (by decide) (by decide) x y hw)

theorem fifth_ne_of_label_eq (x y : ZMod 900)
    (h : ZeroE (x - y).val) (hw : x.val % 5 = y.val % 5)
    (hl : label x = label y) : x.val % 25 / 5 ≠ y.val % 25 / 5 := by
  intro hh
  have h₂ := diff_mod_zero 2 (by decide) (by decide) x y (congrArg Prod.fst hl)
  have h₃ := diff_mod_zero 3 (by decide) (by decide) x y (congrArg Prod.snd hl)
  have hx := Nat.mod_add_div (x.val % 25) 5
  have hy := Nat.mod_add_div (y.val % 25) 5
  rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 25)] at hx hy
  have he : x.val % 25 = y.val % 25 := by omega
  have h₂₅ := diff_mod_zero 25 (by decide) (by decide) x y he
  unfold ZeroE at h
  omega

theorem card_le_of_mapsTo_injOn {α β : Type*} [DecidableEq β]
    (A : Finset α) (B : Finset β) (f : α → β)
    (hm : ∀ x ∈ A, f x ∈ B) (hi : Set.InjOn f (↑A : Set α)) :
    A.card ≤ B.card := by
  calc
    A.card = (A.image f).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ B.card := Finset.card_le_card (by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact hm a ha)

theorem card_disjoint_biUnion {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (f : ι → Finset α)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) :
    (s.biUnion f).card = ∑ i ∈ s, (f i).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → Disjoint (f j) (f k) := by
      intro j hj k hk hjk
      exact h j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk
    have hd : Disjoint (f i) (s.biUnion f) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      obtain ⟨j, hj, haj⟩ := Finset.mem_biUnion.mp hb
      have hij : i ≠ j := by
        intro e
        subst j
        exact hi hj
      exact Finset.disjoint_left.mp
        (h i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj) hij) ha haj
    rw [Finset.biUnion_insert, Finset.card_union_of_disjoint hd,
      Finset.sum_insert hi, ih hs]

end Count

theorem base_card_le (T : Finset (ZMod 900))
    (hT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ZeroF (x - y).val ∧ ZeroE (x - y).val) : T.card ≤ 26 := by
  let W := Finset.range 5
  let A (w : ℕ) := T.filter fun x => x.val % 5 = w
  let L (w : ℕ) := (A w).image Count.label
  let R := (Finset.range 2).product (Finset.range 3)
  have hmem (w : ℕ) (x : ZMod 900) (hx : x ∈ A w) :
      x ∈ T ∧ x.val % 5 = w :=
    Finset.mem_filter.mp hx
  have hin (w : ℕ) (x : ZMod 900) (hx : x ∈ A w) : Count.label x ∈ L w :=
    Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hR : R.card = 6 := by
    change ((Finset.range 2).product (Finset.range 3)).card = 6
    decide
  have hcover : W.biUnion A = T := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.mp hx
      exact (hmem w x hw).1
    · intro hx
      exact Finset.mem_biUnion.mpr
        ⟨x.val % 5, Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),
          Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hAdis : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → Disjoint (A i) (A j) := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun a hx hy =>
      hij ((hmem i a hx).2.symm.trans (hmem j a hy).2)
  have hLdis : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → Disjoint (L i) (L j) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro l hi hj
    obtain ⟨x, hx, ex⟩ := Finset.mem_image.mp hi
    obtain ⟨y, hy, ey⟩ := Finset.mem_image.mp hj
    have hw : x.val % 5 ≠ y.val % 5 := fun e =>
      hij ((hmem i x hx).2.symm.trans (e.trans (hmem j y hy).2))
    have hxy : x ≠ y := fun e => hw (congrArg (fun z : ZMod 900 => z.val % 5) e)
    exact Count.label_ne_of_mod_five_ne x y
      (hT x (hmem i x hx).1 y (hmem j y hy).1 hxy).2 hw (ex.trans ey.symm)
  have hlabels : (∑ w ∈ W, (L w).card) ≤ 6 := by
    rw [← Count.card_disjoint_biUnion W L hLdis, ← hR]
    apply Finset.card_le_card
    intro l hl
    obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
    change (x.val % 2, x.val % 3) ∈ (Finset.range 2).product (Finset.range 3)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),
        Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩
  have hsix (w : ℕ) : (A w).card ≤ 6 := by
    rw [← hR]
    apply Count.card_le_of_mapsTo_injOn (A w) R Count.high
    · intro x _
      change (x.val % 4 / 2, x.val % 9 / 3) ∈
        (Finset.range 2).product (Finset.range 3)
      have hx₄ := Nat.mod_lt x.val (by decide : 0 < 4)
      have hx₉ := Nat.mod_lt x.val (by decide : 0 < 9)
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    · intro x hx y hy he
      by_contra hxy
      have hw := (hmem w x hx).2.trans (hmem w y hy).2.symm
      exact Count.high_ne_of_mod_five_eq x y
        (hT x (hmem w x hx).1 y (hmem w y hy).1 hxy).1 hw he
  have hfive (w : ℕ) (hw : (L w).card ≤ 1) : (A w).card ≤ 5 := by
    have hsame (x y : ZMod 900) (hx : x ∈ A w) (hy : y ∈ A w) :
        Count.label x = Count.label y := by
      by_contra hne
      have hsub : ({Count.label x, Count.label y} : Finset (ℕ × ℕ)) ⊆ L w := by
        intro l hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact hin w x hx
        · exact hin w y hy
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hc
      omega
    have hbound : (A w).card ≤ (Finset.range 5).card := by
      apply Count.card_le_of_mapsTo_injOn (A w) (Finset.range 5)
        (fun x => x.val % 25 / 5)
      · intro x _
        have hb := Nat.mod_lt x.val (by decide : 0 < 25)
        exact Finset.mem_range.mpr (by omega)
      · intro x hx y hy he
        by_contra hxy
        have hr := (hmem w x hx).2.trans (hmem w y hy).2.symm
        exact Count.fifth_ne_of_label_eq x y
          (hT x (hmem w x hx).1 y (hmem w y hy).1 hxy).2 hr (hsame x y hx hy) he
    simpa only [Finset.card_range] using hbound
  have hlocal (w : ℕ) : (A w).card ≤ 4 + (L w).card := by
    by_cases h₀ : (L w).card = 0
    · have he : A w = ∅ := by
        apply Finset.ext
        intro x
        constructor
        · intro hx
          have hp : 0 < (L w).card := Finset.card_pos.mpr ⟨Count.label x, hin w x hx⟩
          exact False.elim (by omega)
        · simp
      simp [he]
    · by_cases h₁ : (L w).card ≤ 1
      · have hb := hfive w h₁
        omega
      · have hb := hsix w
        omega
  calc
    T.card = ∑ w ∈ W, (A w).card := by
      simpa only [hcover] using Count.card_disjoint_biUnion W A hAdis
    _ ≤ ∑ w ∈ W, (4 + (L w).card) := Finset.sum_le_sum fun w _ => hlocal w
    _ = 20 + ∑ w ∈ W, (L w).card := by
      rw [Finset.sum_add_distrib]
      have hc : (∑ _w ∈ W, (4 : ℕ)) = 20 := by
        change (∑ _w ∈ Finset.range 5, (4 : ℕ)) = 20
        decide
      rw [hc]
    _ ≤ 26 := by omega

end SA1
