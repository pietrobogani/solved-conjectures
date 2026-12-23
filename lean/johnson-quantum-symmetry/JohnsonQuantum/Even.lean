import JohnsonQuantum.Block
import JohnsonQuantum.Strip
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

namespace JohnsonQuantum

open Finset

variable {B : Type*} [CStarAlgebra B] {n r : ℕ}

/-- The hypotheses on `v = w - 1/n` for `n = 2 m + 2`. -/
private structure Centred (m : ℝ) (v : Matrix (Fin n) (Fin n) B) : Prop where
  sa : ∀ i j, IsSelfAdjoint (v i j)
  row_sum : ∀ i, ∑ j, v i j = 0
  col_sum : ∀ j, ∑ i, v i j = 0
  row_sq : ∀ i, ∑ j, v i j * v i j = (1 - 1 / (n : ℝ)) • (1 : B)
  col_sq : ∀ j, ∑ i, v i j * v i j = (1 - 1 / (n : ℝ)) • (1 : B)
  col_line : ∀ i k j, i ≠ k → Line m (1 / (n : ℝ)) (v i j) (v k j)
  row_line : ∀ i j l, j ≠ l → Line m (1 / (n : ℝ)) (v i j) (v i l)
  rect : ∀ i k j l, i ≠ k → j ≠ l → IsRect m (1 / (n : ℝ)) (v i j) (v i l) (v k j) (v k l)

private lemma Centred.transpose {m : ℝ} {v : Matrix (Fin n) (Fin n) B} (h : Centred m v) :
    Centred m v.transpose where
  sa i j := h.sa j i
  row_sum := h.col_sum
  col_sum := h.row_sum
  row_sq := h.col_sq
  col_sq := h.row_sq
  col_line i k j hik := h.row_line j i k hik
  row_line i j l hjl := h.col_line j l i hjl
  rect i k j l hik hjl :=
    have r := h.rect j l i k hjl hik
    { ab := r.ac
      cd := r.bd
      ac := r.ab
      bd := r.cd
      ad := by simp only [Matrix.transpose_apply]; rw [add_comm (v l i)]; exact r.ad
      bc := by
        simp only [Matrix.transpose_apply]
        rw [← neg_eq_zero, ← r.bc]
        simp only [Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul]
        module }

/-- All squares are central. -/
private lemma Centred.sq_comm {m : ℝ} {v : Matrix (Fin n) (Fin n) B} (h : Centred m v)
    (hm : 1 < m) (i j k l : Fin n) : Commute (v i j * v i j) (v k l) := by
  rcases eq_or_ne i k with rfl | hik
  · rcases eq_or_ne j l with rfl | hjl
    · exact (Commute.refl _).mul_left (Commute.refl _)
    · exact (h.row_line i j l hjl).sq_comm hm
  rcases eq_or_ne j l with rfl | hjl
  · exact (h.col_line i k j hik).sq_comm hm
  exact (h.rect i k j l hik hjl).sq_comm hm (h.sa _ _) (h.sa _ _)

private lemma Centred.strip {m : ℝ} {v : Matrix (Fin n) (Fin n) B} (h : Centred m v)
    (hm : 1 < m) (hn : (n : ℝ) = 2 * m + 2) {i k : Fin n} (hik : i ≠ k) :
    Strip m (v i) (v k) where
  hn := hn
  p_sum := h.row_sum i
  q_sum := h.row_sum k
  p_sq := h.row_sq i
  q_sq := h.row_sq k
  rect j l hjl :=
    { h.rect i k j l hik hjl with
      sq := by
        intro s hs t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
        rcases hs with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl <;>
          exact h.sq_comm hm _ _ _ _ }

/-- **E7.** Two entries in one column commute. -/
private lemma Centred.col_commute {m : ℝ} {v : Matrix (Fin n) (Fin n) B} (h : Centred m v)
    (hm : 1 < m) (hn : (n : ℝ) = 2 * m + 2) (i k j : Fin n) : Commute (v i j) (v k j) := by
  classical
  let := CStarAlgebra.spectralOrder B
  have := CStarAlgebra.spectralOrderedRing B
  rcases eq_or_ne i k with rfl | hik
  · exact Commute.refl _
  set κ : ℝ := 1 / (n : ℝ) with hκ
  set ω : ℝ := 1 - 2 * κ with hω
  have hm0 : m ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by rw [hn]; linarith
  have hnκ : (n : ℝ) * κ = 1 := by rw [hκ]; field_simp
  have hκm : κ * (2 * m + 2) = 1 := by rw [← hn, mul_comm]; exact hnκ
  have hn2 : (2 : ℝ) < n := by rw [hn]; linarith
  let ζ : Fin n → B := fun i => v i j * v i j - κ ^ 2 • (1 : B)
  have central : ∀ a b, Commute (ζ a) (ζ b) := fun a b => by
    refine Commute.sub_left ?_ ((Commute.one_left _).smul_left _)
    exact ((h.sq_comm hm a j b j).mul_right (h.sq_comm hm a j b j)).sub_right
      ((Commute.one_right _).smul_right _)
  have sumζ : ∑ a, ζ a = ω • (1 : B) := by
    simp only [ζ, sum_sub_distrib, h.col_sq, sum_const, card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← sub_smul, ← hκ]
    congr 1
    rw [hω, pow_two, ← mul_assoc, hnκ]
    ring
  have quad : ∀ a b, a ≠ b → (ζ a + ζ b) * (ζ a + ζ b) = ω • (ζ a + ζ b) := by
    intro a b hab
    have q := (h.strip hm hn hab).quad hm j
    have hσ : v a j * v a j + v b j * v b j - (2 / (n : ℝ) ^ 2) • (1 : B) = ζ a + ζ b := by
      have : (2 / (n : ℝ) ^ 2) = κ ^ 2 + κ ^ 2 := by rw [hκ]; ring
      rw [this, add_smul]
      simp only [ζ]
      abel
    have hω' : (1 - 2 / (n : ℝ)) = ω := by rw [hω, hκ]; ring
    simp only at q
    rw [hσ, hω', mul_sub, mul_smul_comm, mul_one, sub_eq_zero] at q
    exact q.symm
  -- summing over all pairs
  have cross : ∑ a, ∑ b ∈ univ.erase a, ζ a * ζ b = 0 := by
    set Q := ∑ a, ζ a * ζ a with hQ
    have hC : ∑ a, ∑ b ∈ univ.erase a, ζ a * ζ b = (ω ^ 2) • (1 : B) - Q := by
      simp only [sum_erase_eq_sub (mem_univ _), sum_sub_distrib, ← mul_sum, ← sum_mul, ← hQ,
        sumζ, smul_mul_smul_comm, mul_one, sq]
    have hsum : ∑ a, ∑ b ∈ univ.erase a, (ζ a + ζ b) * (ζ a + ζ b)
        = ∑ a, ∑ b ∈ univ.erase a, ω • (ζ a + ζ b) :=
      sum_congr rfl fun a _ => sum_congr rfl fun b hb => quad a b (ne_of_mem_erase hb).symm
    have hR : ∑ a, ∑ b ∈ univ.erase a, ω • (ζ a + ζ b)
        = (2 * ((n : ℝ) - 1) * ω ^ 2) • (1 : B) := by
      simp only [sum_erase_eq_sub (mem_univ _), sum_sub_distrib, ← smul_sum, sum_add_distrib,
        sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, sumζ]
      module
    have hL : ∑ a, ∑ b ∈ univ.erase a, (ζ a + ζ b) * (ζ a + ζ b)
        = (2 * ((n : ℝ) - 2)) • Q + (2 * ω ^ 2) • (1 : B) := by
      have e : ∀ a b, (ζ a + ζ b) * (ζ a + ζ b)
          = ζ a * ζ a + ζ b * ζ b + (2 : ℝ) • (ζ a * ζ b) := fun a b => by
        rw [add_mul, mul_add, mul_add, (central b a).eq, two_smul]
        abel
      simp only [e, sum_add_distrib, ← smul_sum]
      rw [hC]
      simp only [sum_erase_eq_sub (mem_univ _), sum_sub_distrib, sum_const, card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, ← smul_sum, ← hQ]
      module
    have : (2 * ((n : ℝ) - 2)) • (Q - (ω ^ 2) • (1 : B)) = 0 := by
      have := hL.symm.trans (hsum.trans hR)
      rw [← sub_eq_zero] at this
      rw [← this]
      module
    have hQω := sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (by
      have : (n : ℝ) - 2 ≠ 0 := by linarith
      exact mul_ne_zero two_ne_zero this))
    rw [hC, hQω, sub_self]
  -- the commutator
  have comm : ∀ a b, a ≠ b →
      ⁅v a j, v b j⁆ * ⁅v a j, v b j⁆ = (-4 : ℝ) • (ζ a * ζ b) := by
    intro a b hab
    set x := v a j with hx
    set y := v b j with hy
    have hxy : Commute (x * x) y := h.sq_comm hm a j b j
    have hyx : Commute (y * y) x := h.sq_comm hm b j a j
    have h1 : x * (y * y) * x = (y * y) * (x * x) := by rw [← hyx.eq, mul_assoc]
    have h2 : y * (x * x) * y = (x * x) * (y * y) := by rw [← hxy.eq, mul_assoc]
    have hcc : (x * x) * (y * y) = (y * y) * (x * x) := (hxy.mul_right hxy).eq
    have key : ⁅x, y⁆ * ⁅x, y⁆
        = (x * y + y * x) * (x * y + y * x) - (4 : ℝ) • ((x * x) * (y * y)) := by
      have e : ⁅x, y⁆ * ⁅x, y⁆ = (x * y + y * x) * (x * y + y * x)
          - (2 : ℝ) • (x * (y * y) * x) - (2 : ℝ) • (y * (x * x) * y) := by
        rw [Ring.lie_def, two_smul, two_smul]
        noncomm_ring
      rw [e, h1, h2, ← hcc]
      module
    have line := h.col_line a b j hab
    unfold Line at line
    rw [← hx, ← hy, ← hκ] at line
    have hza : x * x = ζ a + κ ^ 2 • (1 : B) := by simp [ζ, hx]
    have hzb : y * y = ζ b + κ ^ 2 • (1 : B) := by simp [ζ, hy]
    have anti : m • (x * y + y * x) = (κ * ω) • (1 : B) - (ζ a + ζ b) := by
      have : m • (x * y + y * x) = κ • (1 : B) - x * x - y * y := by
        rw [← line]; abel
      rw [this, hza, hzb]
      have : κ * ω = κ - κ ^ 2 - κ ^ 2 := by rw [hω]; ring
      rw [this, sub_smul, sub_smul]
      abel
    have big : (m ^ 2) • (⁅x, y⁆ * ⁅x, y⁆) = (m ^ 2) • ((-4 : ℝ) • (ζ a * ζ b)) := by
      have hsq : (m ^ 2) • ((x * y + y * x) * (x * y + y * x))
          = ((κ * ω) • (1 : B) - (ζ a + ζ b)) * ((κ * ω) • (1 : B) - (ζ a + ζ b)) := by
        rw [← anti, smul_mul_smul_comm, sq]
      have c1 : κ ^ 2 * ω ^ 2 = 4 * m ^ 2 * κ ^ 4 := by
        have : ω = 2 * m * κ := by rw [hω]; linear_combination -hκm
        rw [this]; ring
      have c2 : ω - 2 * (κ * ω) - 4 * m ^ 2 * κ ^ 2 = 0 := by
        have : ω = 2 * m * κ := by rw [hω]; linear_combination -hκm
        rw [this]; linear_combination (-(2 * m * κ)) * hκm
      rw [key, smul_sub, hsq, hza, hzb]
      have expand : ((κ * ω) • (1 : B) - (ζ a + ζ b)) * ((κ * ω) • (1 : B) - (ζ a + ζ b))
          = (κ ^ 2 * ω ^ 2) • (1 : B) - (2 * (κ * ω)) • (ζ a + ζ b)
            + (ζ a + ζ b) * (ζ a + ζ b) := by
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
        module
      have expand2 : (ζ a + κ ^ 2 • (1 : B)) * (ζ b + κ ^ 2 • (1 : B))
          = ζ a * ζ b + κ ^ 2 • (ζ a + ζ b) + (κ ^ 4) • (1 : B) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
        module
      rw [expand, expand2, quad a b hab, c1]
      rw [← sub_eq_zero]
      refine Eq.trans (b := (ω - 2 * (κ * ω) - 4 * m ^ 2 * κ ^ 2) • (ζ a + ζ b)) (by module)
        (by rw [c2, zero_smul])
    exact smul_right_injective B (pow_ne_zero 2 hm0) big
  have skew : ∀ a b, star ⁅v a j, v b j⁆ = -⁅v a j, v b j⁆ := fun a b => by
    rw [Ring.lie_def, star_sub, star_mul, star_mul, (h.sa a j).star_eq, (h.sa b j).star_eq,
      neg_sub]
  have total : ∑ a, ∑ b ∈ univ.erase a, star ⁅v a j, v b j⁆ * ⁅v a j, v b j⁆ = 0 := by
    have : ∀ a, ∀ b ∈ univ.erase a,
        star ⁅v a j, v b j⁆ * ⁅v a j, v b j⁆ = (4 : ℝ) • (ζ a * ζ b) := fun a b hb => by
      rw [skew, neg_mul, comm a b (ne_of_mem_erase hb).symm, ← neg_smul, neg_neg]
    rw [sum_congr rfl fun a _ => sum_congr rfl (this a)]
    simp only [← smul_sum, cross, smul_zero]
  have h1 := (sum_eq_zero_iff_of_nonneg fun a _ => sum_nonneg fun b _ =>
    star_mul_self_nonneg _).1 total i (mem_univ _)
  have h2 := (sum_eq_zero_iff_of_nonneg fun b _ => star_mul_self_nonneg _).1 h1 k
    (mem_erase.2 ⟨hik.symm, mem_univ _⟩)
  rw [commute_iff_lie_eq]
  exact (CStarRing.star_mul_self_eq_zero_iff _).1 h2

private lemma Centred.commute {m : ℝ} {v : Matrix (Fin n) (Fin n) B} (h : Centred m v)
    (hm : 1 < m) (hn : (n : ℝ) = 2 * m + 2) (i j k l : Fin n) : Commute (v i j) (v k l) := by
  have row : ∀ i j l, Commute (v i j) (v i l) := fun i j l =>
    h.transpose.col_commute hm hn j l i
  rcases eq_or_ne i k with rfl | hik
  · exact row i j l
  rcases eq_or_ne j l with rfl | hjl
  · exact h.col_commute hm hn i k j
  have e := (h.rect i k j l hik hjl).ad
  have z : ⁅v i j - v k l, v i l + v k j⁆ = 0 := by
    have h1 := (row i j l).eq
    have h2 := (h.col_commute hm hn i k j).eq
    have h3 := (h.col_commute hm hn i k l).eq
    have h4 := (row k j l).eq
    simp only [Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, h1, h2, ← h3, ← h4]
    abel
  rw [z, add_zero] at e
  rw [commute_iff_lie_eq]
  exact (smul_eq_zero.1 e).resolve_left (by linarith)

private lemma centred_of_block {m : ℝ} {w : Matrix (Fin n) (Fin n) B} (h : Block m w)
    (hn : (n : ℝ) = 2 * m + 2) (hm : 1 < m)
    (sqr : ∀ i, ∑ j, w i j * w i j = 1) (sqc : ∀ j, ∑ i, w i j * w i j = 1) :
    Centred m (Matrix.of fun i j => w i j - (1 / (n : ℝ)) • (1 : B)) := by
  set κ : ℝ := 1 / (n : ℝ) with hκ
  have hn0 : (n : ℝ) ≠ 0 := by rw [hn]; linarith
  have hnκ : (n : ℝ) * κ = 1 := by rw [hκ]; field_simp
  have hκm : κ * (2 * m + 2) = 1 := by rw [← hn, mul_comm]; exact hnκ
  have sum0 : ∀ f : Fin n → B, ∑ a, f a = 1 → ∑ a, (f a - κ • (1 : B)) = 0 := fun f hf => by
    rw [sum_sub_distrib, hf, sum_const, card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hnκ, one_smul, sub_self]
  have sqf : ∀ a : B, (a - κ • (1 : B)) * (a - κ • 1) = a * a - (2 * κ) • a + κ ^ 2 • 1 := by
    intro a
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  have sumsq : ∀ f : Fin n → B, ∑ a, f a = 1 → ∑ a, f a * f a = 1 →
      ∑ a, (f a - κ • (1 : B)) * (f a - κ • 1) = (1 - κ) • (1 : B) := fun f hf hf2 => by
    simp only [sqf, sum_add_distrib, sum_sub_distrib, ← smul_sum, hf, hf2, sum_const,
      card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have : κ ^ 2 * (n : ℝ) = κ := by rw [pow_two, mul_assoc, mul_comm κ (n : ℝ), hnκ, mul_one]
    rw [this]
    module
  have line : ∀ a b : B,
      m • (a * b + b * a) + a * a + b * b = a + b →
      Line m κ (a - κ • 1) (b - κ • 1) := fun a b hab => by
    unfold Line
    have cross : ∀ a b : B, (a - κ • (1 : B)) * (b - κ • 1)
        = a * b - κ • a - κ • b + κ ^ 2 • 1 := fun a b => by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    have c1 : κ - 2 * (m * κ ^ 2) - 2 * κ ^ 2 = 0 := by linear_combination (-κ) * hκm
    have c2 : 1 - 2 * (m * κ) - 2 * κ = 0 := by linear_combination -hκm
    rw [cross, cross, sqf, sqf, ← sub_eq_zero]
    rw [← sub_eq_zero] at hab
    have key : m • (a * b - κ • a - κ • b + κ ^ 2 • (1 : B)
          + (b * a - κ • b - κ • a + κ ^ 2 • (1 : B)))
        + (a * a - (2 * κ) • a + κ ^ 2 • (1 : B)) + (b * b - (2 * κ) • b + κ ^ 2 • (1 : B))
        - κ • (1 : B)
        = (m • (a * b + b * a) + a * a + b * b - (a + b))
          + (1 - 2 * (m * κ) - 2 * κ) • (a + b)
          - (κ - 2 * (m * κ ^ 2) - 2 * κ ^ 2) • (1 : B) := by module
    rw [key, hab, c1, c2]
    simp
  have lie : ∀ a b : B, ⁅a - κ • (1 : B), b - κ • 1⁆ = ⁅a, b⁆ := fun a b => by
    simp only [Ring.lie_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  refine ⟨fun i j => ?_, fun i => sum0 _ (h.row_sum i), fun j => sum0 _ (h.col_sum j),
    fun i => sumsq _ (h.row_sum i) (sqr i), fun j => sumsq _ (h.col_sum j) (sqc j),
    fun i k j hik => line _ _ (h.col_line i k j hik),
    fun i j l hjl => line _ _ (h.row_line i j l hjl), fun i k j l hik hjl => ?_⟩
  · exact (h.sa i j).sub ((IsSelfAdjoint.all κ).smul (IsSelfAdjoint.one B))
  -- the two rectangle relations, added
  have rect : ∀ j l, j ≠ l →
      (2 * m) • ⁅w i j, w k l⁆ + ⁅w i j - w k l, w i l + w k j⁆ = 0 := fun j l hjl => by
    have s := congrArg₂ (· + ·) (h.col_rect i k j l hik hjl) (h.row_rect i k j l hik hjl)
    simp only [add_zero] at s
    rw [← s]
    simp only [Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul]
    module
  have shift : ∀ a b c d : B, (2 * m) • ⁅a, d⁆ + ⁅a - d, b + c⁆ = 0 →
      (2 * m) • ⁅a - κ • (1 : B), d - κ • 1⁆
        + ⁅(a - κ • 1) - (d - κ • 1), (b - κ • 1) + (c - κ • 1)⁆ = 0 := fun a b c d e => by
    rw [lie, ← e]
    congr 1
    simp only [Ring.lie_def, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one]
    module
  exact {
    ab := line _ _ (h.row_line i j l hjl)
    cd := line _ _ (h.row_line k j l hjl)
    ac := line _ _ (h.col_line i k j hik)
    bd := line _ _ (h.col_line i k l hik)
    ad := shift _ _ _ _ (rect j l hjl)
    bc := shift _ _ _ _ (rect l j hjl.symm) }

/-- **E7.** For `n = 2 r ≥ 6` all entries of the compression commute. -/
theorem Block.commute_of_eq {w : Matrix (Fin n) (Fin n) B} (h : Block ((r : ℝ) - 1) w)
    (hr : 3 ≤ r) (hn : n = 2 * r) : ∀ i j k l, Commute (w i j) (w k l) := by
  intro i j k l
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hn' : (n : ℝ) = 2 * ((r : ℝ) - 1) + 2 := by
    rw [hn]; push_cast; ring
  have hm : (1 : ℝ) < (r : ℝ) - 1 := by linarith
  have hc := centred_of_block h hn' hm
    (h.sum_sq_row (by omega) (by omega)) (h.sum_sq_col (by omega) (by omega))
  have := hc.commute hm hn' i j k l
  have back : ∀ a b, w a b = (Matrix.of fun i j => w i j - (1 / (n : ℝ)) • (1 : B)) a b
      + (1 / (n : ℝ)) • (1 : B) := fun a b => by simp
  rw [back i j, back k l]
  have one : ∀ x : B, Commute x ((1 / (n : ℝ)) • (1 : B)) := fun x =>
    (Commute.one_right x).smul_right _
  exact ((this.add_right (one _)).add_left (((one _).symm).add_right (one _)))

end JohnsonQuantum
