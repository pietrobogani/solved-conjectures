import QI1.LowerCompact

set_option linter.unusedSectionVars false

open Finset
noncomputable section
open scoped Classical
namespace QI1
variable {d : ℕ} [NeZero d]

theorem delete_Tp {S S' : Finset ℕ} (hS' : S' ⊆ S) (hSO : S ⊆ orbits d) {c x : ℕ → ℝ}
    (h : Tp d S c x) (hdel : ∀ i ∈ S, i ∉ S' → c i * x i ≤ 0) :
    Tp d S' (restr S' c) (restr S' x) ∧ Q d (restr S' x) ≤ Q d x := by
  obtain ⟨hT, hQ⟩ := delete_coords hS' hSO h.1 hdel
  exact ⟨⟨hT, fun i hi => by simp [restr, hi],
    fun i hi => by simp only [restr, hi, if_true]; exact h.2.2 i (hS' hi)⟩, hQ⟩

theorem exists_isMinQ
    (hbound : ∀ i ∈ orbits d, ∃ b : ℝ, ∀ (S : Finset ℕ) (c : ℕ → ℝ), i ∈ S → CS d S c → c i ≤ b)
    (h0 : ∃ S ⊆ orbits d, ∃ c x, Tp d S c x) : ∃ m, IsMinQ d m := by
  have hper : ∀ S : Finset ℕ, ∃ m : ℝ, (S ⊆ orbits d ∧ ∃ c x, Tp d S c x) →
      ∃ c x, Tp d S c x ∧ Q d x = m ∧ ∀ c' x', Tp d S c' x' → m ≤ Q d x' := by
    intro S
    by_cases h : S ⊆ orbits d ∧ ∃ c x, Tp d S c x
    · obtain ⟨c, x, hT, hmin⟩ := exists_min_S hbound h.1 h.2
      exact ⟨Q d x, fun _ => ⟨c, x, hT, rfl, hmin⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose f hf using hper
  let F := (orbits d).powerset.filter (fun S => ∃ c x, Tp d S c x)
  obtain ⟨S0, hS0, c0, x0, h0⟩ := h0
  have hF : F.Nonempty := ⟨S0, by simp only [F, Finset.mem_filter, Finset.mem_powerset]; exact ⟨hS0, c0, x0, h0⟩⟩
  obtain ⟨S1, hS1, hmin⟩ := Finset.exists_min_image F f hF
  simp only [F, Finset.mem_filter, Finset.mem_powerset] at hS1
  obtain ⟨hS1O, hS1T⟩ := hS1
  refine ⟨f S1, ?_, ?_⟩
  · obtain ⟨c, x, hT, hq, -⟩ := hf S1 ⟨hS1O, hS1T⟩
    exact ⟨S1, hS1O, c, x, hT, hq⟩
  · intro S hSO c x hT
    have hSF : S ∈ F := by simp only [F, Finset.mem_filter, Finset.mem_powerset]; exact ⟨hSO, c, x, hT⟩
    obtain ⟨-, -, -, -, hm⟩ := hf S ⟨hSO, c, x, hT⟩
    exact (hmin S hSF).trans (hm c x hT)

theorem exists_good_min {m : ℝ} (hm : IsMinQ d m) :
    ∃ S ⊆ orbits d, ∃ c x, Tp d S c x ∧ Q d x = m ∧ (∀ i ∈ S, 0 < x i) ∧ (∀ i ∈ S, 0 < c i) := by
  let F := (orbits d).powerset.filter (fun S => ∃ c x, Tp d S c x ∧ Q d x = m)
  obtain ⟨S0, hS0, c0, x0, h0, hq0⟩ := hm.1
  have hF : F.Nonempty := ⟨S0, by
    simp only [F, Finset.mem_filter, Finset.mem_powerset]; exact ⟨hS0, c0, x0, h0, hq0⟩⟩
  obtain ⟨S, hSF, hmin⟩ := Finset.exists_min_image F Finset.card hF
  simp only [F, Finset.mem_filter, Finset.mem_powerset] at hSF
  obtain ⟨hSO, c, x, hT, hq⟩ := hSF
  have key : ∀ i ∈ S, 0 < x i ∧ 0 < c i := by
    intro i hi
    by_contra hcon
    have hx0 := hT.1.1 i
    have hc0 := hT.2.2 i hi
    have hprod : c i * x i ≤ 0 := by
      by_cases hxi : 0 < x i
      · have : ¬ 0 < c i := fun h => hcon ⟨hxi, h⟩
        have : c i = 0 := le_antisymm (not_lt.1 this) hc0
        simp [this]
      · have : x i = 0 := le_antisymm (not_lt.1 hxi) hx0
        simp [this]
    have hdel : ∀ j ∈ S, j ∉ S.erase i → c j * x j ≤ 0 := by
      intro j hj hjn
      have : j = i := by
        by_contra hne; exact hjn (Finset.mem_erase.2 ⟨hne, hj⟩)
      subst this; exact hprod
    obtain ⟨hT', hQ'⟩ := delete_Tp (Finset.erase_subset i S) hSO hT hdel
    have h1 : m ≤ Q d (restr (S.erase i) x) :=
      hm.2 (S.erase i) ((Finset.erase_subset i S).trans hSO) _ _ hT'
    have h2 : Q d (restr (S.erase i) x) = m := le_antisymm (hQ'.trans hq.le) h1
    have hmem : S.erase i ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨(Finset.erase_subset i S).trans hSO, _, _, hT', h2⟩
    have := hmin _ hmem
    have := Finset.card_erase_lt_of_mem hi
    omega
  exact ⟨S, hSO, c, x, hT, hq, fun i hi => (key i hi).1, fun i hi => (key i hi).2⟩

theorem dot_div (S : Finset ℕ) (c x : ℕ → ℝ) (D : ℝ) :
    dot S c (fun i => x i / D) = dot S c x / D := by
  unfold dot; rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun i _ => by ring)

/-- A4 + A5: scaling and tangency at the minimiser. -/
theorem tangency {m : ℝ} (hm : IsMinQ d m) {S : Finset ℕ} (hSO : S ⊆ orbits d) {x c' : ℕ → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hxs : ∀ i ∉ S, x i = 0) (hxpos : ∀ i ∈ S, 0 < x i) (hQ : Q d x = m)
    (hCS : CS d S c') (hdot : 1 ≤ dot S c' x) :
    dot S c' x = 1 ∧ ∀ i ∈ S, ∑ j ∈ S, x j + x i / (mult d i : ℝ) = m * c' i := by
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h; simp [dot] at hdot; linarith
  obtain ⟨i0, hi0⟩ := hne
  have hmpos : 0 < m := hQ ▸ Q_pos (fun i _ => hx0 i) (hSO hi0) (hxpos i0 hi0)
  have hD1 : dot S c' x = 1 := by
    by_contra hne1
    have hD : 1 < dot S c' x := lt_of_le_of_ne hdot (Ne.symm hne1)
    have hT : Tg d S c' (fun i => x i / dot S c' x) := by
      refine ⟨fun i => div_nonneg (hx0 i) (by linarith), fun i hi => by simp [hxs i hi], hCS, ?_⟩
      rw [dot_div, div_self (by linarith : dot S c' x ≠ 0)]
    have := hm.le_Tg hSO hT
    rw [Q_div, hQ] at this
    have h2 : 1 < dot S c' x ^ 2 := by nlinarith
    have := (div_lt_self hmpos h2)
    linarith
  refine ⟨hD1, fun i hi => ?_⟩
  set δ0 : ℕ → ℝ := fun j => if j = i then 1 else 0 with hδ0
  have hsd0 : ∑ j ∈ S, δ0 j = 1 := by simp [hδ0, hi]
  have hxd0 : ∑ j ∈ S, x j * δ0 j / (mult d j : ℝ) = x i / (mult d i : ℝ) := by
    have : ∀ j ∈ S, x j * δ0 j / (mult d j : ℝ) = if j = i then x i / (mult d i : ℝ) else 0 := by
      intro j hj
      by_cases h : j = i
      · subst h; simp [hδ0]
      · simp [hδ0, h]
    rw [Finset.sum_congr rfl this]; simp [hi]
  have hdotδ : dot S c' (fun j => δ0 j - c' i * x j) = 0 := by
    have : ∑ j ∈ S, c' j * δ0 j = c' i := by
      have : ∀ j ∈ S, c' j * δ0 j = if j = i then c' i else 0 := by
        intro j hj; by_cases h : j = i
        · subst h; simp [hδ0]
        · simp [hδ0, h]
      rw [Finset.sum_congr rfl this]; simp [hi]
    unfold dot
    simp only [mul_sub, Finset.sum_sub_distrib, this]
    have h2 : ∑ j ∈ S, c' j * (c' i * x j) = c' i * dot S c' x := by
      unfold dot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [h2, hD1]; ring
  have hcore := tangency_core hm hSO hx0 hxs hxpos hQ hCS hD1
    (δ := fun j => δ0 j - c' i * x j) (fun j hj => by
      have : j ≠ i := fun h => hj (h ▸ hi)
      simp [hδ0, this, hxs j hj]) hdotδ
  rw [Bf_sub_smul, ← Q_eq_Bf hSO hxs, hQ] at hcore
  unfold Bf at hcore
  rw [hsd0, hxd0] at hcore
  linarith

theorem dot_add_left (S : Finset ℕ) (c δ g : ℕ → ℝ) (ε : ℝ) :
    dot S (fun i => c i + ε * δ i) g = dot S c g + ε * dot S δ g := by
  unfold dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- A6: spanning.  The tight generators span the coordinate space of `S`. -/
theorem spanning {m : ℝ} (hm : IsMinQ d m) {S : Finset ℕ} (hSO : S ⊆ orbits d) {x c : ℕ → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hxs : ∀ i ∉ S, x i = 0) (hxpos : ∀ i ∈ S, 0 < x i) (hQ : Q d x = m)
    (hCS : CS d S c) (hdot : dot S c x = 1) {δ : ℕ → ℝ} (hδs : ∀ i ∉ S, δ i = 0)
    (horth : ∀ g ∈ gens d, (∀ i ∉ S, g i = 0) → dot S c g = 1 → dot S δ g = 0) :
    ∀ i, δ i = 0 := by
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h; simp [dot] at hdot
  obtain ⟨i0, hi0⟩ := hne
  have hmpos : 0 < m := hQ ▸ Q_pos (fun i _ => hx0 i) (hSO hi0) (hxpos i0 hi0)
  -- main claim for `δ` with `dot S δ x ≥ 0`
  have key : ∀ δ : ℕ → ℝ, (∀ i ∉ S, δ i = 0) →
      (∀ g ∈ gens d, (∀ i ∉ S, g i = 0) → dot S c g = 1 → dot S δ g = 0) →
      0 ≤ dot S δ x → ∀ i, δ i = 0 := by
    intro δ hδs horth hδx
    set G := (gens_finite (d := d)).toFinset.filter
      (fun g => (∀ i ∉ S, g i = 0) ∧ dot S c g < 1) with hG
    obtain ⟨ε, hε, hεG⟩ := exists_eps G (fun g => dot S δ g) (fun g => 1 - dot S c g) (by
      intro g hg
      simp only [hG, Finset.mem_filter] at hg
      linarith [hg.2.2])
    have hCS' : CS d S (fun i => c i + ε * δ i) := by
      intro g hg hgs
      rw [dot_add_left]
      rcases (hCS g hg hgs).lt_or_eq with hlt | heq
      · have hgG : g ∈ G := by
          simp only [hG, Finset.mem_filter, Set.Finite.mem_toFinset]; exact ⟨hg, hgs, hlt⟩
        have := hεG g hgG
        have h2 : ε * dot S δ g ≤ ε * |dot S δ g| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
        linarith
      · rw [horth g hg hgs heq, heq]; simp
    have hdot' : 1 ≤ dot S (fun i => c i + ε * δ i) x := by
      rw [dot_add_left, hdot]; nlinarith
    obtain ⟨-, hM'⟩ := tangency hm hSO hx0 hxs hxpos hQ hCS' hdot'
    obtain ⟨-, hM⟩ := tangency hm hSO hx0 hxs hxpos hQ hCS hdot.ge
    intro i
    by_cases hi : i ∈ S
    · have h1 := hM' i hi
      have h2 := hM i hi
      have : m * (ε * δ i) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hmpos.ne'
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd h hε.ne'
        · exact h
    · exact hδs i hi
  by_cases hδx : 0 ≤ dot S δ x
  · exact key δ hδs horth hδx
  · have := key (fun i => -δ i) (fun i hi => by simp [hδs i hi])
      (fun g hg hgs hg1 => by
        have := horth g hg hgs hg1
        unfold dot at this ⊢; simp only [neg_mul, Finset.sum_neg_distrib, this, neg_zero])
      (by unfold dot at hδx ⊢; simp only [neg_mul, Finset.sum_neg_distrib]; linarith)
    intro i; have := this i; linarith

end QI1
