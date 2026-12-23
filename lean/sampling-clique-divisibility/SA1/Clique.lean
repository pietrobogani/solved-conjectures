import SA1.Graph
import SA1.Count
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

namespace SA1

namespace Clique

private def reduce900 : ZMod 1800 →+* ZMod 900 :=
  ZMod.castHom (by norm_num : 900 ∣ 1800) (ZMod 900)

private theorem reduce900_val (x : ZMod 1800) :
    (reduce900 x).val = x.val % 900 := by
  have h : reduce900 (x.val : ZMod 1800) = (x.val : ZMod 900) :=
    map_natCast reduce900 x.val
  rw [ZMod.natCast_zmod_val] at h
  rw [h, ZMod.val_natCast]

private theorem zero_mod_iff (a : ℕ) :
    (ZeroF (a % 900) ∧ ZeroE (a % 900)) ↔ (ZeroF a ∧ ZeroE a) := by
  have h2 : (a % 900) % 2 = a % 2 := by
    apply Nat.mod_mod_of_dvd <;> decide
  have h3 : (a % 900) % 3 = a % 3 := by
    apply Nat.mod_mod_of_dvd <;> decide
  have h4 : (a % 900) % 4 = a % 4 := by
    apply Nat.mod_mod_of_dvd <;> decide
  have h5 : (a % 900) % 5 = a % 5 := by
    apply Nat.mod_mod_of_dvd <;> decide
  have h9 : (a % 900) % 9 = a % 9 := by
    apply Nat.mod_mod_of_dvd <;> decide
  have h25 : (a % 900) % 25 = a % 25 := by
    apply Nat.mod_mod_of_dvd <;> decide
  simp only [ZeroF, ZeroE, h2, h3, h4, h5, h9, h25]

end Clique

theorem card_le_52 (T : Finset (ZMod 1800)) (hT : IsDifferenceClique (idem mask) T) :
    T.card ≤ 52 := by
  have hbase : (T.image Clique.reduce900).card ≤ 26 := by
    apply base_card_le
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have hab : a ≠ b := fun h => hxy (congrArg Clique.reduce900 h)
    have hz := (idem_mask_eq_zero_iff (a - b)).mp (hT a ha b hb hab)
    have hv : (Clique.reduce900 a - Clique.reduce900 b).val = (a - b).val % 900 := by
      rw [← map_sub, Clique.reduce900_val]
    rcases hz with h | h
    · have hv0 : (Clique.reduce900 a - Clique.reduce900 b).val = 0 := by
        rw [hv, h] <;> decide
      have hz0 : Clique.reduce900 a - Clique.reduce900 b = 0 := by
        have hc := congrArg (fun n : ℕ => (n : ZMod 900)) hv0
        simpa only [ZMod.natCast_zmod_val, Nat.cast_zero] using hc
      exact (hxy (sub_eq_zero.mp hz0)).elim
    · rw [hv]
      exact (Clique.zero_mod_iff (a - b).val).mpr h
  let g : ZMod 1800 → ZMod 900 × ℕ := fun x => (Clique.reduce900 x, x.val / 900)
  have hg : Function.Injective g := by
    intro x y h
    have hrem : x.val % 900 = y.val % 900 := by
      have hc := congrArg (fun p : ZMod 900 × ℕ => p.1.val) h
      change (Clique.reduce900 x).val = (Clique.reduce900 y).val at hc
      simpa only [Clique.reduce900_val] using hc
    have hquot : x.val / 900 = y.val / 900 := congrArg Prod.snd h
    have hval : x.val = y.val := by omega
    have hc := congrArg (fun n : ℕ => (n : ZMod 1800)) hval
    simpa only [ZMod.natCast_zmod_val] using hc
  have hsub : T.image g ⊆ (T.image Clique.reduce900) ×ˢ Finset.range 2 := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
    apply Finset.mem_range.mpr
    change x.val / 900 < 2
    have hlt : x.val < 1800 := ZMod.val_lt x
    omega
  calc
    T.card = (T.image g).card := (Finset.card_image_of_injective T hg).symm
    _ ≤ ((T.image Clique.reduce900) ×ˢ Finset.range 2).card :=
      Finset.card_le_card hsub
    _ = (T.image Clique.reduce900).card * 2 := by
      rw [Finset.card_product, Finset.card_range]
    _ ≤ 52 := by omega

def baseList : List ℕ := [200,680,260,290,770,801,381,861,891,471,577,157,637,667,247,353,833,413,
  443,23,504,84,564,694,274,754]

def witness : Finset (ZMod 1800) :=
  ((baseList ++ baseList.map (· + 900)).map (Nat.cast)).toFinset

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem witness_card : witness.card = 52 := by
  decide +kernel

namespace Clique

private def witnessList : List ℕ := baseList ++ baseList.map (· + 900)

private theorem witnessList_lt : ∀ a ∈ witnessList, a < 1800 := by
  have h : witnessList.all (fun a => decide (a < 1800)) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem witnessList_pairs :
    ∀ a ∈ witnessList, ∀ b ∈ witnessList,
      a = b ∨ (a + 1800 - b) % 1800 = 900 ∨
        (ZeroF ((a + 1800 - b) % 1800) ∧ ZeroE ((a + 1800 - b) % 1800)) := by
  have h : witnessList.all (fun a => witnessList.all (fun b =>
      decide (a = b ∨ (a + 1800 - b) % 1800 = 900 ∨
        (ZeroF ((a + 1800 - b) % 1800) ∧ ZeroE ((a + 1800 - b) % 1800))))) =
      true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

private theorem val_sub_natCast (a b : ℕ) (hb : b < 1800) :
    ((a : ZMod 1800) - (b : ZMod 1800)).val = (a + 1800 - b) % 1800 := by
  have he : a + 1800 - b + b = a + 1800 :=
    Nat.sub_add_cancel (by omega)
  have hmod : ((1800 : ℕ) : ZMod 1800) = 0 := by decide
  have hc : ((a + 1800 - b : ℕ) : ZMod 1800) + (b : ZMod 1800) =
      (a : ZMod 1800) := by
    calc
      _ = ((a + 1800 - b + b : ℕ) : ZMod 1800) := (Nat.cast_add _ _).symm
      _ = (a : ZMod 1800) := by rw [he, Nat.cast_add, hmod, add_zero]
  rw [← eq_sub_of_add_eq hc, ZMod.val_natCast]

end Clique

theorem witness_clique : IsDifferenceClique (idem mask) witness := by
  intro x hx y hy hxy
  change x ∈ (Clique.witnessList.map (fun n : ℕ => (n : ZMod 1800))).toFinset at hx
  change y ∈ (Clique.witnessList.map (fun n : ℕ => (n : ZMod 1800))).toFinset at hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  apply (idem_mask_eq_zero_iff _).mpr
  rw [Clique.val_sub_natCast a b (Clique.witnessList_lt b hb)]
  rcases Clique.witnessList_pairs a ha b hb with hab | h
  · exact (hxy (congrArg (fun n : ℕ => (n : ZMod 1800)) hab)).elim
  · exact h

end SA1
