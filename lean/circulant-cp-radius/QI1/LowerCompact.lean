import QI1.LowerTan
import Mathlib.Topology.Order.Compact

set_option linter.unusedSectionVars false

open Finset
noncomputable section
open scoped Classical
namespace QI1
variable {d : ℕ} [NeZero d]

theorem closed_imp {X : Type*} [TopologicalSpace X] (P : Prop) {s : Set X} (hs : IsClosed s) :
    IsClosed {p : X | P → p ∈ s} := by
  by_cases hP : P
  · simpa [hP] using hs
  · simp [hP]

theorem exists_min_S
    (hbound : ∀ i ∈ orbits d, ∃ b : ℝ, ∀ (S : Finset ℕ) (c : ℕ → ℝ), i ∈ S → CS d S c → c i ≤ b)
    {S : Finset ℕ} (hS : S ⊆ orbits d) (h0 : ∃ c x, Tp d S c x) :
    ∃ c x, Tp d S c x ∧ ∀ c' x', Tp d S c' x' → Q d x ≤ Q d x' := by
  obtain ⟨c0, x0, h0⟩ := h0
  set q0 := Q d x0 with hq0
  have hq0nn : 0 ≤ q0 := Q_nonneg x0
  have hb : ∀ i, ∃ b : ℝ, i ∈ orbits d → ∀ (S : Finset ℕ) (c : ℕ → ℝ), i ∈ S → CS d S c → c i ≤ b := by
    intro i
    by_cases hi : i ∈ orbits d
    · obtain ⟨b, hb⟩ := hbound i hi
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose B hB using hb
  let K : Set ((ℕ → ℝ) × (ℕ → ℝ)) := {p | Tp d S p.1 p.2 ∧ Q d p.2 ≤ q0}
  have hK0 : (c0, x0) ∈ K := ⟨h0, le_rfl⟩
  have hsub : K ⊆ (Set.pi Set.univ (fun i => Set.Icc (0 : ℝ) (max (B i) 0))) ×ˢ
      (Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) (1 + q0))) := by
    rintro ⟨c, x⟩ ⟨⟨⟨hx0, hxs, hCS, hdot⟩, hcs, hc0⟩, hQ⟩
    refine ⟨fun i _ => ?_, fun i _ => ?_⟩
    · by_cases hi : i ∈ S
      · exact ⟨hc0 i hi, (hB i (hS hi) S c hi hCS).trans (le_max_left _ _)⟩
      · have h : c i = 0 := hcs i hi
        show c i ∈ Set.Icc (0 : ℝ) (max (B i) 0)
        rw [h]; simp
    · refine ⟨hx0 i, ?_⟩
      by_cases hi : i ∈ S
      · have hle : x i ≤ tot d x := Finset.single_le_sum (f := x) (fun j _ => hx0 j) (hS hi)
        have ht : tot d x ^ 2 ≤ q0 := (tot_sq_le_Q x).trans hQ
        have ht0 : 0 ≤ tot d x := Finset.sum_nonneg (fun j _ => hx0 j)
        nlinarith
      · rw [hxs i hi]; linarith
  have hclosed : IsClosed K := by
    have hcont1 : ∀ i, Continuous (fun p : (ℕ → ℝ) × (ℕ → ℝ) => p.1 i) :=
      fun i => (continuous_apply i).comp continuous_fst
    have hcont2 : ∀ i, Continuous (fun p : (ℕ → ℝ) × (ℕ → ℝ) => p.2 i) :=
      fun i => (continuous_apply i).comp continuous_snd
    have e : K = (⋂ i, {p : (ℕ → ℝ) × (ℕ → ℝ) | 0 ≤ p.2 i}) ∩
        (⋂ i, {p | i ∉ S → p ∈ {p : (ℕ → ℝ) × (ℕ → ℝ) | p.2 i = 0}}) ∩
        (⋂ i, {p | i ∉ S → p ∈ {p : (ℕ → ℝ) × (ℕ → ℝ) | p.1 i = 0}}) ∩
        (⋂ i, {p | i ∈ S → p ∈ {p : (ℕ → ℝ) × (ℕ → ℝ) | 0 ≤ p.1 i}}) ∩
        (⋂ g, {p | (g ∈ gens d ∧ ∀ i ∉ S, g i = 0) →
            p ∈ {p : (ℕ → ℝ) × (ℕ → ℝ) | dot S p.1 g ≤ 1}}) ∩
        {p | 1 ≤ dot S p.1 p.2} ∩ {p | Q d p.2 ≤ q0} := by
      ext p
      simp only [K, Tp, Tg, CS, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨⟨⟨h1, h2, h3, h4⟩, h5, h6⟩, h7⟩
        exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h5⟩, h6⟩, fun g hg => h3 g hg.1 hg.2⟩, h4⟩, h7⟩
      · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h5⟩, h6⟩, h3⟩, h4⟩, h7⟩
        exact ⟨⟨⟨h1, h2, fun g hg hs => h3 g ⟨hg, hs⟩, h4⟩, h5, h6⟩, h7⟩
    rw [e]
    refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter
      (IsClosed.inter ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · exact isClosed_iInter (fun i => isClosed_le continuous_const (hcont2 i))
    · exact isClosed_iInter (fun i => closed_imp _ (isClosed_eq (hcont2 i) continuous_const))
    · exact isClosed_iInter (fun i => closed_imp _ (isClosed_eq (hcont1 i) continuous_const))
    · exact isClosed_iInter (fun i => closed_imp _ (isClosed_le continuous_const (hcont1 i)))
    · refine isClosed_iInter (fun g => closed_imp _ (isClosed_le ?_ continuous_const))
      exact continuous_finsetSum _ (fun i _ => (hcont1 i).mul continuous_const)
    · refine isClosed_le continuous_const ?_
      exact continuous_finsetSum _ (fun i _ => (hcont1 i).mul (hcont2 i))
    · refine isClosed_le ?_ continuous_const
      unfold Q tot
      exact (continuous_finsetSum _ (fun i _ => hcont2 i)).pow 2 |>.add
        (continuous_finsetSum _ (fun i _ => ((hcont2 i).pow 2).div_const _))
  have hcomp : IsCompact K :=
    IsCompact.of_isClosed_subset
      ((isCompact_univ_pi (fun i => isCompact_Icc)).prod (isCompact_univ_pi (fun i => isCompact_Icc)))
      hclosed hsub
  have hcontQ : Continuous (fun p : (ℕ → ℝ) × (ℕ → ℝ) => Q d p.2) := by
    unfold Q tot
    have hcont2 : ∀ i, Continuous (fun p : (ℕ → ℝ) × (ℕ → ℝ) => p.2 i) :=
      fun i => (continuous_apply i).comp continuous_snd
    exact (continuous_finsetSum _ (fun i _ => hcont2 i)).pow 2 |>.add
        (continuous_finsetSum _ (fun i _ => ((hcont2 i).pow 2).div_const _))
  obtain ⟨⟨c, x⟩, hpK, hmin⟩ := hcomp.exists_isMinOn ⟨(c0, x0), hK0⟩ hcontQ.continuousOn
  refine ⟨c, x, hpK.1, fun c' x' hT' => ?_⟩
  by_cases hle : Q d x' ≤ q0
  · exact hmin (show (c', x') ∈ K from ⟨hT', hle⟩)
  · exact hpK.2.trans (not_le.1 hle).le

end QI1
