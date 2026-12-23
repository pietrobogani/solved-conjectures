import QI1.Fourier
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Factor polytope (P1-P6) -/

open Finset

noncomputable section
open scoped Classical

namespace QI1

variable {d : ℕ} [NeZero d]

open Module in
/-- Linear algebra: finitely many functionals with trivial common kernel contain `dim V` of them
with trivial common kernel. -/
theorem exists_sub_card {V ι : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [DecidableEq ι] (A : Finset ι) (f : ι → V →ₗ[ℝ] ℝ)
    (h : ∀ v, (∀ j ∈ A, f j v = 0) → v = 0) :
    ∃ I ⊆ A, I.card = finrank ℝ V ∧ ∀ v, (∀ j ∈ I, f j v = 0) → v = 0 := by
  classical
  let g : A → Module.Dual ℝ V := fun j => f j
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ g
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  let W : Subspace ℝ (Module.Dual ℝ V) := Submodule.span ℝ (Set.range (g ∘ a))
  have hco : W.dualCoannihilator = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    apply h
    intro j hj
    have : g ⟨j, hj⟩ ∈ W := by
      rw [show W = Submodule.span ℝ (Set.range g) from hsp]
      exact Submodule.subset_span ⟨_, rfl⟩
    exact (Submodule.mem_dualCoannihilator _).1 hv _ this
  have hcard := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  rw [hco, finrank_bot, add_zero, finrank_span_eq_card hli] at hcard
  refine ⟨Finset.univ.image (fun k => (a k).1), ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
    exact (a k).2
  · rw [Finset.card_image_of_injective _ (fun x y hxy => ha (Subtype.ext hxy))]
    simpa using hcard
  · intro v hv
    have : v ∈ W.dualCoannihilator := by
      rw [Submodule.mem_dualCoannihilator]
      intro φ hφ
      refine Submodule.span_induction (p := fun φ _ => φ v = 0) ?_ ?_ ?_ ?_ hφ
      · rintro _ ⟨k, rfl⟩
        exact hv _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro c x _ hx; simp [hx]
    rwa [hco] at this

theorem mult_posR (d i : ℕ) : (0 : ℝ) < (mult d i : ℝ) := by
  unfold mult; split_ifs <;> norm_num

/-- The linear part of the sample. -/
def linMap (d : ℕ) [NeZero d] (S : Finset ℕ) (j : ZMod d) : (ℕ → ℝ × ℝ) →ₗ[ℝ] ℝ :=
  ∑ i ∈ S, (Real.cos (angle (i : ZMod d) j) • (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.proj i) +
    Real.sin (angle (i : ZMod d) j) • (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.proj i))

theorem sample_eq_lin (S : Finset ℕ) (z : ℕ → ℝ × ℝ) (j : ZMod d) :
    sample d S z j = 1 + linMap d S j z := by
  simp only [sample, linMap, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem sample_combo (S : Finset ℕ) (z y : ℕ → ℝ × ℝ) (a b : ℝ) (hab : a + b = 1) (j : ZMod d) :
    sample d S (a • z + b • y) j = a * sample d S z j + b * sample d S y j := by
  simp only [sample_eq_lin, map_add, map_smul, smul_eq_mul]
  have : b = 1 - a := by linarith
  subst this
  ring

theorem sample_add_smul (S : Finset ℕ) (z δ : ℕ → ℝ × ℝ) (t : ℝ) (j : ZMod d) :
    sample d S (z + t • δ) j = sample d S z j + t * linMap d S j δ := by
  simp only [sample_eq_lin, map_add, map_smul, smul_eq_mul]
  ring

theorem continuous_sample (S : Finset ℕ) (j : ZMod d) :
    Continuous fun z : ℕ → ℝ × ℝ => sample d S z j := by
  unfold sample
  fun_prop

/-- P1: `P_S` is convex. -/
theorem P1_convex {S : Finset ℕ} (_hS : S ⊆ orbits d) : Convex ℝ (PS d S) := by
  intro x hx y hy a b ha hb hab
  refine ⟨⟨fun i hi => ?_, fun i hi h2 => ?_⟩, fun j => ?_⟩
  · simp [hx.1.1 i hi, hy.1.1 i hi]
  · simp [hx.1.2 i hi h2, hy.1.2 i hi h2]
  · rw [sample_combo S x y a b hab]
    have := hx.2 j
    have := hy.2 j
    positivity

theorem vertexOf_spec {S : Finset ℕ} {I : Finset (ZMod d)} (h : IsVertexSel d S I) :
    vertexOf d S I ∈ CoefSpace d S ∧ ∀ j ∈ I, sample d S (vertexOf d S I) j = 0 := by
  obtain ⟨_, hex⟩ := h
  unfold vertexOf
  rw [dif_pos hex]
  exact hex.exists.choose_spec

theorem vertexOf_eq {S : Finset ℕ} {I : Finset (ZMod d)} (h : IsVertexSel d S I) {z : ℕ → ℝ × ℝ}
    (hz : z ∈ CoefSpace d S) (hI : ∀ j ∈ I, sample d S z j = 0) : vertexOf d S I = z :=
  h.2.unique (vertexOf_spec h) ⟨hz, hI⟩

/-- Helper: every `e ∈ E_S` is the power vector of some `z ∈ P_S` (unfolds the definition of `E`). -/
theorem E_subset_evec {S : Finset ℕ} {e : ℕ → ℝ} (he : e ∈ E d S) :
    ∃ z ∈ PS d S, e = evec d S z := by
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨hsel, hnn⟩ := (Finset.mem_filter.1 hI).2
  exact ⟨_, ⟨(vertexOf_spec hsel).1, hnn⟩, rfl⟩

/-- P5a: `P_{S'} ⊆ P_S` for `S' ⊆ S` (zero blocks), preserving samples and power vectors. -/
theorem P5_embed {S S' : Finset ℕ} (_hS : S ⊆ orbits d) (hSS : S' ⊆ S) {z : ℕ → ℝ × ℝ}
    (hz : z ∈ PS d S') :
    z ∈ PS d S ∧ (∀ j, sample d S z j = sample d S' z j) ∧ evec d S z = evec d S' z := by
  have hs : ∀ j, sample d S z j = sample d S' z j := fun j => by
    unfold sample
    congr 1
    refine (Finset.sum_subset hSS fun i _ hi' => ?_).symm
    simp [hz.1.1 i hi']
  refine ⟨⟨⟨fun i hi => hz.1.1 i fun h => hi (hSS h), fun i hi h2 => ?_⟩, fun j => ?_⟩, hs, ?_⟩
  · by_cases h : i ∈ S'
    · exact hz.1.2 i h h2
    · simp [hz.1.1 i h]
  · rw [hs j]; exact hz.2 j
  · funext i
    unfold evec
    by_cases h : i ∈ S'
    · simp [h, hSS h]
    · by_cases h2 : i ∈ S
      · simp [h, h2, power, hz.1.1 i h]
      · simp [h, h2]

/-- P5′: if `z ∈ P_{S'}` and the power vector of `z` vanishes off `S`, then the restriction of `z`
to `S` lies in `P_S` with the same samples and power vector. -/
theorem P5_restrict {S S' : Finset ℕ} (_hS : S ⊆ orbits d) (_hS' : S' ⊆ orbits d)
    {z : ℕ → ℝ × ℝ} (hz : z ∈ PS d S') (hvan : ∀ i, i ∉ S → evec d S' z i = 0) :
    (fun i => if i ∈ S then z i else 0) ∈ PS d S ∧
      (∀ j, sample d S (fun i => if i ∈ S then z i else 0) j = sample d S' z j) ∧
      evec d S (fun i => if i ∈ S then z i else 0) = evec d S' z := by
  have hzero : ∀ i, i ∉ S → z i = 0 := fun i hi => by
    by_cases h : i ∈ S'
    · have h1 := hvan i hi
      simp only [evec, h, if_true, power] at h1
      have hm : (0 : ℝ) < (mult d i : ℝ) := by unfold mult; split_ifs <;> norm_num
      have h2 : (z i).1 ^ 2 + (z i).2 ^ 2 = 0 := by
        rcases div_eq_zero_iff.1 h1 with h3 | h3
        · exact h3
        · exact absurd h3 hm.ne'
      have a1 : (z i).1 = 0 := by nlinarith [sq_nonneg (z i).1, sq_nonneg (z i).2]
      have a2 : (z i).2 = 0 := by nlinarith [sq_nonneg (z i).1, sq_nonneg (z i).2]
      exact Prod.ext a1 a2
    · exact hz.1.1 i h
  have heq : (fun i => if i ∈ S then z i else 0) = z := by
    funext i
    by_cases h : i ∈ S
    · simp [h]
    · simp [h, hzero i h]
  rw [heq]
  have hs : ∀ j, sample d S z j = sample d S' z j := fun j => by
    unfold sample
    congr 1
    calc ∑ i ∈ S, ((z i).1 * Real.cos (angle (i : ZMod d) j) + (z i).2 * Real.sin (angle (i : ZMod d) j))
        = ∑ i ∈ S ∪ S', ((z i).1 * Real.cos (angle (i : ZMod d) j) + (z i).2 * Real.sin (angle (i : ZMod d) j)) := by
          refine Finset.sum_subset Finset.subset_union_left fun i _ hi => ?_
          simp [hzero i hi]
      _ = _ := by
          refine (Finset.sum_subset Finset.subset_union_right fun i _ hi => ?_).symm
          simp [hz.1.1 i hi]
  refine ⟨⟨⟨fun i hi => hzero i hi, fun i hi h2 => ?_⟩, fun j => ?_⟩, hs, ?_⟩
  · by_cases h : i ∈ S'
    · exact hz.1.2 i h h2
    · simp [hz.1.1 i h]
  · rw [hs j]; exact hz.2 j
  · funext i
    unfold evec
    by_cases h : i ∈ S
    · by_cases h' : i ∈ S'
      · simp [h, h']
      · simp [h, h', power, hz.1.1 i h']
    · by_cases h' : i ∈ S'
      · have := hvan i h
        simp only [evec, h', if_true] at this
        simp [h, h', this]
      · simp [h, h']

/-- P6 (linear algebra): a family `F` of vectors with `e · w₀ = 1` for a `w₀` supported on `S` and
no nonzero `S`-supported `w` orthogonal to all of `F` contains `|S|` vectors for which
`e · w = 1` has a unique `S`-supported solution. -/
theorem P6 {S : Finset ℕ} {F : Finset (ℕ → ℝ)} {w₀ : ℕ → ℝ} (hw₀ : ∀ i ∉ S, w₀ i = 0)
    (h1 : ∀ e ∈ F, dot S e w₀ = 1)
    (hspan : ∀ w : ℕ → ℝ, (∀ i ∉ S, w i = 0) → (∀ e ∈ F, dot S e w = 0) → ∀ i, w i = 0) :
    ∃ R ⊆ F, R.card = S.card ∧ ∃! w : ℕ → ℝ, (∀ i ∉ S, w i = 0) ∧ ∀ e ∈ R, dot S e w = 1 := by
  let f : (ℕ → ℝ) → ((S → ℝ) →ₗ[ℝ] ℝ) := fun e => ∑ i : S, e i • LinearMap.proj i
  have hf : ∀ e (v : S → ℝ), f e v = ∑ i : S, e i * v i := fun e v => by simp [f]
  let ext : (S → ℝ) → ℕ → ℝ := fun v i => if h : i ∈ S then v ⟨i, h⟩ else 0
  have hdot : ∀ e v, dot S e (ext v) = f e v := fun e v => by
    rw [hf, dot, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ext]
  obtain ⟨R, hRF, hRc, hRk⟩ := exists_sub_card F f (fun v hv => by
    funext i
    have := hspan (ext v) (fun i hi => by simp [ext, hi]) (fun e he => by rw [hdot]; exact hv e he) i.1
    simpa [ext] using this)
  refine ⟨R, hRF, by simpa using hRc, w₀, ⟨hw₀, fun e he => h1 e (hRF he)⟩, fun w ⟨hw, hwR⟩ => ?_⟩
  let v : S → ℝ := fun i => w i - w₀ i
  have hv : v = 0 := hRk v fun e he => by
    have : dot S e (ext v) = 0 := by
      have e1 : ext v = fun i => w i - w₀ i := by
        funext i; by_cases h : i ∈ S
        · simp [ext, v, h]
        · simp [ext, h, hw i h, hw₀ i h]
      rw [e1, dot]
      simp only [mul_sub, Finset.sum_sub_distrib]
      have := hwR e he
      have := h1 e (hRF he)
      unfold dot at *
      linarith
    rw [← hdot]; exact this
  funext i
  by_cases h : i ∈ S
  · have := congrFun hv ⟨i, h⟩
    simp only [v, Pi.zero_apply] at this
    linarith
  · rw [hw i h, hw₀ i h]

/-- P1: `P_S` is compact (closed, and bounded by `0 ≤ u_z ≤ d`). -/
theorem P1_compact {S : Finset ℕ} (hS : S ⊆ orbits d) : IsCompact (PS d S) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hbound : ∀ z ∈ PS d S, ∀ i, z i ∈ Set.Icc (-(2 * (d : ℝ))) (2 * d) ×ˢ
      Set.Icc (-(2 * (d : ℝ))) (2 * d) := by
    intro z hz i
    by_cases hi : i ∈ S
    · have hsum := F6_sum hS hz.1
      have hsq := F6_sq hS hz.1
      have hu : ∀ j, sample d S z j ≤ d := fun j => by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun k => sample d S z k) (fun k _ => hz.2 k) (Finset.mem_univ j)
      have hsq2 : ∑ j, sample d S z j ^ 2 ≤ d * d := by
        calc ∑ j, sample d S z j ^ 2 ≤ ∑ j, (d : ℝ) * sample d S z j :=
              Finset.sum_le_sum fun j _ => by
                have := hz.2 j; have := hu j; nlinarith
          _ = d * d := by rw [← Finset.mul_sum, hsum]
      have hE : 1 + ∑ k ∈ S, evec d S z k ≤ d := by
        rw [hsq] at hsq2
        have : (d : ℝ) * (1 + ∑ k ∈ S, evec d S z k) ≤ d * d := hsq2
        exact le_of_mul_le_mul_left this (by linarith)
      have hnn : ∀ k ∈ S, 0 ≤ evec d S z k := fun k hk => by
        have := mult_posR d k
        simp only [evec, hk, if_true, power]; positivity
      have hei : evec d S z i ≤ ∑ k ∈ S, evec d S z k :=
        Finset.single_le_sum hnn hi
      have hpow : power d z i ≤ d := by
        have : evec d S z i = power d z i := by simp [evec, hi]
        linarith
      have hm := mult_posR d i
      have hm2 : (mult d i : ℝ) ≤ 2 := by unfold mult; split_ifs <;> norm_num
      have hsum2 : (z i).1 ^ 2 + (z i).2 ^ 2 ≤ 2 * d := by
        have : (z i).1 ^ 2 + (z i).2 ^ 2 = power d z i * mult d i := by
          unfold power; field_simp
        rw [this]
        have : 0 ≤ power d z i := by unfold power; positivity
        nlinarith
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg (z i).1, sq_nonneg (z i).2]
    · rw [hz.1.1 i hi]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
  have hK : IsCompact (Set.pi Set.univ fun _ : ℕ => Set.Icc (-(2 * (d : ℝ))) (2 * d) ×ˢ
      Set.Icc (-(2 * (d : ℝ))) (2 * d)) := isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_Icc
  refine hK.of_isClosed_subset ?_ fun z hz i _ => hbound z hz i
  have h1 : IsClosed {z : ℕ → ℝ × ℝ | ∀ i, i ∉ S → z i = 0} := by
    have : {z : ℕ → ℝ × ℝ | ∀ i, i ∉ S → z i = 0} = ⋂ i, {z | i ∉ S → z i = 0} := by ext; simp
    rw [this]
    refine isClosed_iInter fun i => ?_
    by_cases h : i ∈ S
    · simp [h]
    · simp only [h, not_false_eq_true, true_implies]
      exact isClosed_eq (continuous_apply i) continuous_const
  have h2 : IsClosed {z : ℕ → ℝ × ℝ | ∀ i ∈ S, 2 * i = d → (z i).2 = 0} := by
    have : {z : ℕ → ℝ × ℝ | ∀ i ∈ S, 2 * i = d → (z i).2 = 0} = ⋂ i, ⋂ (_ : i ∈ S), ⋂ (_ : 2 * i = d), {z | (z i).2 = 0} := by ext; simp
    rw [this]
    refine isClosed_iInter fun i => isClosed_iInter fun hi => isClosed_iInter fun h2 => ?_
    exact isClosed_eq ((continuous_apply i).snd) continuous_const
  have h3 : IsClosed {z : ℕ → ℝ × ℝ | ∀ j, 0 ≤ sample d S z j} := by
    have : {z : ℕ → ℝ × ℝ | ∀ j, 0 ≤ sample d S z j} = ⋂ j, {z | 0 ≤ sample d S z j} := by ext; simp
    rw [this]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_sample S j)
  have : PS d S = {z | ∀ i, i ∉ S → z i = 0} ∩ {z | ∀ i ∈ S, 2 * i = d → (z i).2 = 0} ∩
      {z | ∀ j, 0 ≤ sample d S z j} := by
    ext z; simp [PS, CoefSpace, and_assoc]
  rw [this]
  exact (h1.inter h2).inter h3
/-! ### Dimension of the coefficient space -/

/-- The coefficient space as a submodule. -/
def CSm (d : ℕ) (S : Finset ℕ) : Submodule ℝ (ℕ → ℝ × ℝ) where
  carrier := CoefSpace d S
  add_mem' := fun {x y} hx hy =>
    ⟨fun i hi => by simp [hx.1 i hi, hy.1 i hi], fun i hi h2 => by simp [hx.2 i hi h2, hy.2 i hi h2]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  smul_mem' := fun c x hx =>
    ⟨fun i hi => by simp [hx.1 i hi], fun i hi h2 => by simp [hx.2 i hi h2]⟩

/-- Index set of free real coordinates. -/
def idx (d : ℕ) (S : Finset ℕ) : Finset (ℕ × Fin 2) :=
  (S ×ˢ Finset.univ).filter fun p => p.2 = 0 ∨ 2 * p.1 ≠ d

theorem card_idx (d : ℕ) (S : Finset ℕ) : (idx d S).card = nCols d S := by
  unfold idx nCols
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two]
  by_cases h : 2 * i = d <;> simp [mult, h]

/-- Coordinates of an element of the coefficient space. -/
def coordMap (d : ℕ) (S : Finset ℕ) : CSm d S →ₗ[ℝ] (idx d S → ℝ) :=
  LinearMap.pi fun p => if p.1.2 = 0 then
    (LinearMap.fst ℝ ℝ ℝ).comp ((LinearMap.proj p.1.1).comp (CSm d S).subtype)
  else (LinearMap.snd ℝ ℝ ℝ).comp ((LinearMap.proj p.1.1).comp (CSm d S).subtype)

theorem coordMap_apply (S : Finset ℕ) (z : CSm d S) (p : idx d S) :
    coordMap d S z p = if p.1.2 = 0 then (z.1 p.1.1).1 else (z.1 p.1.1).2 := by
  simp only [coordMap, LinearMap.pi_apply]
  split_ifs <;> rfl

theorem coordMap_bij (S : Finset ℕ) : Function.Bijective (coordMap d S) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    apply Subtype.ext
    funext i
    show z.1 i = 0
    by_cases hi : i ∈ S
    · have h0 : (z.1 i).1 = 0 := by
        have := congrFun hz ⟨(i, 0), by simp [idx, hi]⟩
        simpa [coordMap_apply] using this
      have h1 : (z.1 i).2 = 0 := by
        by_cases h2 : 2 * i = d
        · exact z.2.2 i hi h2
        · have := congrFun hz ⟨(i, 1), by simp [idx, hi, h2]⟩
          simpa [coordMap_apply] using this
      exact Prod.ext h0 h1
    · exact z.2.1 i hi
  · intro c
    let z : ℕ → ℝ × ℝ := fun i =>
      (if h : (i, (0 : Fin 2)) ∈ idx d S then c ⟨_, h⟩ else 0,
       if h : (i, (1 : Fin 2)) ∈ idx d S then c ⟨_, h⟩ else 0)
    have hz : z ∈ CoefSpace d S := ⟨fun i hi => by simp [z, idx, hi], fun i hi h2 => by simp [z, idx, h2]⟩
    refine ⟨⟨z, hz⟩, ?_⟩
    funext ⟨⟨i, k⟩, hk⟩
    rw [coordMap_apply]
    fin_cases k
    · have hk' : (i, (0 : Fin 2)) ∈ idx d S := hk
      simp [z, hk']
    · have hk' : (i, (1 : Fin 2)) ∈ idx d S := hk
      simp [z, hk']

/-- The coefficient space is isomorphic to its coordinates. -/
def CSequiv (S : Finset ℕ) : CSm d S ≃ₗ[ℝ] (idx d S → ℝ) :=
  LinearEquiv.ofBijective (coordMap d S) (coordMap_bij S)

instance fdCS (S : Finset ℕ) : FiniteDimensional ℝ (CSm d S) :=
  LinearEquiv.finiteDimensional (CSequiv S).symm

theorem finrank_CSm (S : Finset ℕ) : Module.finrank ℝ (CSm d S) = nCols d S := by
  rw [(CSequiv S).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_idx]

/-! ### P2 -/

theorem active_kernel {S : Finset ℕ} {z : ℕ → ℝ × ℝ} (hz : z ∈ (PS d S).extremePoints ℝ)
    (δ : ℕ → ℝ × ℝ) (hδ : δ ∈ CoefSpace d S)
    (h0 : ∀ j, sample d S z j = 0 → linMap d S j δ = 0) : δ = 0 := by
  have hzP : z ∈ PS d S := hz.1
  have hev : ∀ᶠ t in nhds (0 : ℝ), ∀ j, sample d S z j ≠ 0 →
      0 < sample d S z j + t * linMap d S j δ := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : sample d S z j = 0
    · exact Filter.Eventually.of_forall fun t h => absurd hj h
    · have hpos : 0 < sample d S z j := lt_of_le_of_ne (hzP.2 j) (Ne.symm hj)
      have hc : Continuous fun t : ℝ => sample d S z j + t * linMap d S j δ := by fun_prop
      have : ∀ᶠ t in nhds (0 : ℝ), 0 < sample d S z j + t * linMap d S j δ :=
        hc.continuousAt.eventually (lt_mem_nhds (by simpa using hpos))
      exact this.mono fun t ht _ => ht
  obtain ⟨ε, hε, hεt⟩ := Metric.eventually_nhds_iff.1 hev
  set t : ℝ := ε / 2 with ht
  have htpos : 0 < t := by positivity
  have hd1 : dist t 0 < ε := by rw [Real.dist_eq, sub_zero, abs_of_pos htpos]; linarith
  have hd2 : dist (-t) 0 < ε := by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos htpos]; linarith
  have hmem : ∀ s : ℝ, dist s 0 < ε → z + s • δ ∈ PS d S := fun s hs => by
    refine ⟨(CSm d S).add_mem hzP.1 ((CSm d S).smul_mem s hδ), fun j => ?_⟩
    rw [sample_add_smul]
    by_cases hj : sample d S z j = 0
    · rw [h0 j hj, hj]; simp
    · exact (hεt hs j hj).le
  have hseg : z ∈ openSegment ℝ (z + (-t) • δ) (z + t • δ) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have := ((mem_extremePoints.1 hz).2 _ (hmem _ hd2) _ (hmem _ hd1) hseg).2
  have h3 : t • δ = 0 := by simpa using this
  rcases smul_eq_zero.1 h3 with h | h
  · exact absurd h htpos.ne'
  · exact h

/-- P2 (EXT): an extreme point of `P_S` has its power vector in `E_S`. -/
theorem P2 {S : Finset ℕ} (_hS : S ⊆ orbits d) {z : ℕ → ℝ × ℝ}
    (hz : z ∈ (PS d S).extremePoints ℝ) : evec d S z ∈ E d S := by
  have hzP : z ∈ PS d S := hz.1
  let A : Finset (ZMod d) := Finset.univ.filter fun j => sample d S z j = 0
  obtain ⟨I, hIA, hIc, hIk⟩ := exists_sub_card A (fun j => (linMap d S j).comp (CSm d S).subtype)
    (by
      intro v hv
      apply Subtype.ext
      exact active_kernel hz v.1 v.2 fun j hj => hv j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))
  have hzI : ∀ j ∈ I, sample d S z j = 0 := fun j hj => (Finset.mem_filter.1 (hIA hj)).2
  have hsel : IsVertexSel d S I := by
    refine ⟨by rw [hIc, finrank_CSm], z, ⟨hzP.1, hzI⟩, fun z' ⟨hz'1, hz'2⟩ => ?_⟩
    have := hIk ⟨z' - z, (CSm d S).sub_mem hz'1 hzP.1⟩ fun j hj => by
      have e1 := sample_eq_lin S z' j
      have e2 := sample_eq_lin S z j
      have := hz'2 j hj
      have := hzI j hj
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, map_sub]
      linarith
    have h2 : z' - z = 0 := congrArg Subtype.val this
    exact sub_eq_zero.1 h2
  have hv := vertexOf_eq hsel hzP.1 hzI
  refine Finset.mem_image.2 ⟨I, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _),
    hsel, by rw [hv]; exact hzP.2⟩, by rw [hv]⟩

/-! ### Strict convexity of the power functional -/


theorem dot_evec_eq (S : Finset ℕ) (w : ℕ → ℝ) (z : ℕ → ℝ × ℝ) :
    dot S (evec d S z) w = ∑ i ∈ S, ((z i).1 ^ 2 + (z i).2 ^ 2) / (mult d i : ℝ) * w i := by
  unfold dot
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [evec, hi, power]

theorem dot_combo (S : Finset ℕ) (w : ℕ → ℝ) (x y : ℕ → ℝ × ℝ) (a b : ℝ) (hab : a + b = 1) :
    dot S (evec d S (a • x + b • y)) w = a * dot S (evec d S x) w + b * dot S (evec d S y) w -
      a * b * ∑ i ∈ S, w i * (((x i).1 - (y i).1) ^ 2 + ((x i).2 - (y i).2) ^ 2) / (mult d i : ℝ) := by
  have hb : b = 1 - a := by linarith
  subst hb
  rw [dot_evec_eq, dot_evec_eq, dot_evec_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm := (mult_posR d i).ne'
  simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  field_simp
  ring

theorem extreme_of_max {S : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ i ∈ S, 0 < w i) {z : ℕ → ℝ × ℝ}
    (hz : z ∈ PS d S)
    (hmax : ∀ x ∈ PS d S, dot S (evec d S x) w ≤ dot S (evec d S z) w) :
    z ∈ (PS d S).extremePoints ℝ := by
  refine mem_extremePoints.2 ⟨hz, fun x hx y hy hseg => ?_⟩
  obtain ⟨a, b, ha, hb, hab, hzeq⟩ := hseg
  have hcomb := dot_combo (d := d) S w x y a b hab
  rw [← hzeq] at hmax ⊢
  have hfx := hmax x hx
  have hfy := hmax y hy
  set Δ := ∑ i ∈ S, w i * (((x i).1 - (y i).1) ^ 2 + ((x i).2 - (y i).2) ^ 2) / (mult d i : ℝ) with hΔ
  have hΔnn : ∀ i ∈ S, 0 ≤ w i * (((x i).1 - (y i).1) ^ 2 + ((x i).2 - (y i).2) ^ 2) / (mult d i : ℝ) :=
    fun i hi => by have := hw i hi; have := mult_posR d i; positivity
  have hΔ0 : 0 ≤ Δ := Finset.sum_nonneg hΔnn
  have hΔle : Δ ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have hab' : 0 < a * b := mul_pos ha hb
    have : 0 < a * b * Δ := mul_pos hab' hcon
    have h3 := mul_le_mul_of_nonneg_left hfx ha.le
    have h4 := mul_le_mul_of_nonneg_left hfy hb.le
    have h5 : a * dot S (evec d S (a • x + b • y)) w + b * dot S (evec d S (a • x + b • y)) w = dot S (evec d S (a • x + b • y)) w := by rw [← add_mul, hab, one_mul]
    linarith
  have hΔeq : Δ = 0 := le_antisymm hΔle hΔ0
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hΔnn).1 hΔeq
  have hxy : x = y := by
    funext i
    by_cases hi : i ∈ S
    · have h1 := hterm i hi
      have hwi := hw i hi
      have hm := mult_posR d i
      have h2 : ((x i).1 - (y i).1) ^ 2 + ((x i).2 - (y i).2) ^ 2 = 0 := by
        rcases div_eq_zero_iff.1 h1 with h | h
        · rcases mul_eq_zero.1 h with h | h
          · exact absurd h hwi.ne'
          · exact h
        · exact absurd h hm.ne'
      have a1 : (x i).1 - (y i).1 = 0 := by nlinarith [sq_nonneg ((x i).1 - (y i).1), sq_nonneg ((x i).2 - (y i).2)]
      have a2 : (x i).2 - (y i).2 = 0 := by nlinarith [sq_nonneg ((x i).1 - (y i).1), sq_nonneg ((x i).2 - (y i).2)]
      exact Prod.ext (sub_eq_zero.1 a1) (sub_eq_zero.1 a2)
    · rw [hx.1.1 i hi, hy.1.1 i hi]
  subst hxy
  have : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
  rw [this]
  exact ⟨rfl, rfl⟩

theorem zero_mem_PS (S : Finset ℕ) : (0 : ℕ → ℝ × ℝ) ∈ PS d S :=
  ⟨⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, fun j => by simp [sample]⟩

theorem continuous_dot_evec (S : Finset ℕ) (w : ℕ → ℝ) :
    Continuous fun z : ℕ → ℝ × ℝ => dot S (evec d S z) w := by
  simp only [dot_evec_eq]
  fun_prop

/-- P3 (VT): if `w > 0` on `S` and `w · e ≤ 1` on `E_S` then `w · e(z) ≤ 1` for all `z ∈ P_S`. -/
theorem P3 {S : Finset ℕ} (hS : S ⊆ orbits d) {w : ℕ → ℝ} (hw : ∀ i ∈ S, 0 < w i)
    (hE : ∀ e ∈ E d S, dot S e w ≤ 1) : ∀ z ∈ PS d S, dot S (evec d S z) w ≤ 1 := by
  intro z hz
  obtain ⟨zs, hzs, hmax⟩ := (P1_compact hS).exists_isMaxOn ⟨0, zero_mem_PS (d := d) S⟩
    (continuous_dot_evec (d := d) S w).continuousOn
  have hext := extreme_of_max hw hzs fun x hx => isMaxOn_iff.1 hmax x hx
  exact (isMaxOn_iff.1 hmax z hz).trans (hE _ (P2 hS hext))

/-- P4: `w > 0` on `S`, `w · e ≤ 1` on `E_S` and `w · e(z) = 1` for `z ∈ P_S` give `e(z) ∈ E_S`. -/
theorem P4 {S : Finset ℕ} (hS : S ⊆ orbits d) {w : ℕ → ℝ} (hw : ∀ i ∈ S, 0 < w i)
    (hE : ∀ e ∈ E d S, dot S e w ≤ 1) {z : ℕ → ℝ × ℝ} (hz : z ∈ PS d S)
    (h1 : dot S (evec d S z) w = 1) : evec d S z ∈ E d S :=
  P2 hS (extreme_of_max hw hz fun x hx => by rw [h1]; exact P3 hS hw hE x hx)

/-- P5b: `E_{{i}}` is nonempty for an orbit `i`. -/
theorem P5_axis_nonempty {i : ℕ} (hi : i ∈ orbits d) : (E d {i}).Nonempty := by
  have hS : ({i} : Finset ℕ) ⊆ orbits d := Finset.singleton_subset_iff.2 hi
  obtain ⟨zs, hzs, hmax⟩ := (P1_compact hS).exists_isMaxOn ⟨0, zero_mem_PS (d := d) _⟩
    (continuous_dot_evec (d := d) ({i} : Finset ℕ) (fun _ => (1 : ℝ))).continuousOn
  exact ⟨_, P2 hS (extreme_of_max (fun _ _ => one_pos) hzs fun x hx => isMaxOn_iff.1 hmax x hx)⟩

/-- P5c: the entries of `E_{{i}}` at `i` are positive. -/
theorem P5_axis_pos {i : ℕ} (hi : i ∈ orbits d) {e : ℕ → ℝ} (he : e ∈ E d {i}) : 0 < e i := by
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨hsel, _⟩ := (Finset.mem_filter.1 hI).2
  have hcard : 0 < I.card := by
    rw [hsel.1]; unfold nCols; simp only [Finset.sum_singleton]; unfold mult; split_ifs <;> norm_num
  obtain ⟨j, hj⟩ := Finset.card_pos.1 hcard
  have hj0 := (vertexOf_spec hsel).2 j hj
  set z := vertexOf d {i} I
  simp only [evec, Finset.mem_singleton, if_true, power]
  have hm := mult_posR d i
  by_contra hneg
  have h2 : (z i).1 ^ 2 + (z i).2 ^ 2 ≤ 0 := by
    by_contra hc
    exact hneg (div_pos (not_le.1 hc) hm)
  have a1 : (z i).1 = 0 := by nlinarith [sq_nonneg (z i).1, sq_nonneg (z i).2]
  have a2 : (z i).2 = 0 := by nlinarith [sq_nonneg (z i).1, sq_nonneg (z i).2]
  simp [sample, a1, a2] at hj0


end QI1
