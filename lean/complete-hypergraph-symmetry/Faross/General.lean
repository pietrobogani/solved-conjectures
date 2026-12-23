import Faross.Edge
import Faross.Lift

/-!
# The general form

Clause (i) of `GeneralAnswer`: if `Γ` has no multi-edges and contains every edge `({x}, {y})`, then
`C(Aut(Γ))` is the universal C⋆-algebra of Def. 3.5.
-/

namespace Faross

universe u w

open scoped BigOperators

private theorem mem_image_perm_iff {V : Type*} [DecidableEq V]
    (σ : Equiv.Perm V) (S : Finset V) (v : V) :
    v ∈ S.image σ ↔ σ.symm v ∈ S := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [Equiv.symm_apply_apply] using hx
  · intro hv
    exact ⟨σ.symm v, hv, σ.apply_symm_apply v⟩

/-- `C(Aut(Γ))` is universal once all solutions of the relations have commuting vertex entries
commuting with the edge entries and satisfy the one-column formula. -/
theorem isUniversal_aut_of_edge {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (Γ : Hypergraph V E) (hinj : Function.Injective fun e => (Γ.s e, Γ.r e))
    (hsol : ∀ (B : Type w) [CStarAlgebra B] (qV : Matrix V V B) (qE : Matrix E E B), Γ.Rel qV qE →
      (∀ x y x' y', Commute (qV x y) (qV x' y')) ∧
      (∀ x y e f, Commute (qV x y) (qE e f)) ∧
      (∀ v g f, (∑ g' with v ∈ Γ.s g', qE g' f) * qE g f = if v ∈ Γ.s g then qE g f else 0) ∧
      (∀ v g f, (∑ g' with v ∈ Γ.r g', qE g' f) * qE g f = if v ∈ Γ.r g then qE g f else 0)) :
    Γ.IsUniversal.{u, w} Γ.autV Γ.autE := by
  refine ⟨Γ.rel_autV_autE, ?_⟩
  intro B _ qV qE hrel
  classical
  obtain ⟨hVV, hVE, hs, hr⟩ := hsol B qV qE hrel
  obtain ⟨P, hP, horth, hsum, hPV⟩ := exists_permProj qV hrel.vertex hVV

  have hinc (S : E → Finset V)
      (hrelS : ∀ v f, (∑ g with v ∈ S g, qE g f) = ∑ x ∈ S f, qV v x)
      (hS : ∀ v g f, (∑ k with v ∈ S k, qE k f) * qE g f =
        if v ∈ S g then qE g f else 0)
      (σ : Equiv.Perm V) (g f : E) (hn : qE g f * P σ ≠ 0) :
      S g = (S f).image σ := by
    apply Finset.ext
    intro v
    have hact : (∑ x ∈ S f, qV v x) * P σ =
        if σ.symm v ∈ S f then P σ else 0 := by
      rw [Finset.sum_mul]
      simp_rw [hPV, ← Equiv.symm_apply_eq σ]
      by_cases hv : σ.symm v ∈ S f
      · rw [if_pos hv]
        calc
          (∑ x ∈ S f, if σ.symm v = x then P σ else 0) =
              (if σ.symm v = σ.symm v then P σ else 0) := by
            apply Finset.sum_eq_single (σ.symm v)
            · intro x _ hx
              simp [Ne.symm hx]
            · intro hx
              exact (hx hv).elim
          _ = P σ := if_pos rfl
      · rw [if_neg hv]
        apply Finset.sum_eq_zero
        intro x hx
        have hne : σ.symm v ≠ x := fun h => hv (h.symm ▸ hx)
        exact if_neg hne
    have hcom : (∑ x ∈ S f, qV v x) * qE g f =
        qE g f * (∑ x ∈ S f, qV v x) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => (hVE v x g f).eq
    have hmul := hS v g f
    rw [hrelS v f] at hmul
    have heq :
        (if v ∈ S g then qE g f * P σ else 0) =
          (if σ.symm v ∈ S f then qE g f * P σ else 0) := by
      calc
        (if v ∈ S g then qE g f * P σ else 0) =
            ((∑ x ∈ S f, qV v x) * qE g f) * P σ := by
          rw [hmul]
          by_cases hv : v ∈ S g <;> simp [hv]
        _ = qE g f * ((∑ x ∈ S f, qV v x) * P σ) := by
          rw [hcom, mul_assoc]
        _ = (if σ.symm v ∈ S f then qE g f * P σ else 0) := by
          rw [hact]
          by_cases hv : σ.symm v ∈ S f <;> simp [hv]
    rw [mem_image_perm_iff]
    by_cases h₁ : v ∈ S g <;> by_cases h₂ : σ.symm v ∈ S f
    · simp [h₁, h₂]
    · exact (hn (by simpa [h₁, h₂] using heq)).elim
    · exact (hn (by simpa [h₁, h₂] using heq.symm)).elim
    · simp [h₁, h₂]

  let M (σ : Equiv.Perm V) (g f : E) : Prop :=
    Γ.s g = (Γ.s f).image σ ∧ Γ.r g = (Γ.r f).image σ
  have hzero (σ : Equiv.Perm V) (g f : E) (hm : ¬ M σ g f) :
      qE g f * P σ = 0 := by
    by_contra hn
    exact hm ⟨hinc Γ.s ((Γ.source_relation_iff qV qE).mp hrel.source) hs σ g f hn,
      hinc Γ.r ((Γ.range_relation_iff qV qE).mp hrel.range) hr σ g f hn⟩
  have hmatch (σ : Equiv.Perm V) (g k f : E) (hg : M σ g f) (hk : M σ k f) :
      g = k :=
    hinj (Prod.ext (hg.1.trans hk.1.symm) (hg.2.trans hk.2.symm))
  have hcol (σ : Equiv.Perm V) (f : E) :
      (∑ g, qE g f * P σ) = P σ := by
    rw [← Finset.sum_mul, hrel.edge.col_sum f, one_mul]
  have hedge (σ : Equiv.Perm V) (g f : E) :
      qE g f * P σ = if M σ g f then P σ else 0 := by
    by_cases hm : M σ g f
    · rw [if_pos hm]
      calc
        qE g f * P σ = ∑ k, qE k f * P σ := by
          symm
          refine Finset.sum_eq_single g (fun k _ hk => ?_) (by simp)
          exact hzero σ k f fun h => hk (hmatch σ k g f h hm)
        _ = P σ := hcol σ f
    · rw [if_neg hm]
      exact hzero σ g f hm

  let ρ : Γ.Aut →* Equiv.Perm V := (MonoidHom.fst _ _).comp Γ.Aut.subtype
  have hAut (a : Γ.Aut) (f : E) : M (ρ a) (a.1.2 f) f :=
    ⟨(a.property f).1.symm, (a.property f).2.symm⟩
  have hρ : Function.Injective ρ := by
    intro a b hab
    change a.1.1 = b.1.1 at hab
    apply Subtype.ext
    refine Prod.ext hab (Equiv.ext fun f => ?_)
    apply hmatch (ρ a) (a.1.2 f) (b.1.2 f) f (hAut a f)
    have hρab : ρ a = ρ b := hab
    rw [hρab]
    exact hAut b f

  have hsupp (σ : Equiv.Perm V) (hσ : P σ ≠ 0) :
      ∃ a : Γ.Aut, ρ a = σ := by
    have hex (f : E) : ∃ g : E, M σ g f := by
      by_contra hn
      apply hσ
      rw [← hcol σ f]
      exact Finset.sum_eq_zero fun g _ => hzero σ g f fun hm => hn ⟨g, hm⟩
    choose τ hτ using hex
    have hτinj : Function.Injective τ := by
      intro f k hfk
      have hs' : (Γ.s f).image σ = (Γ.s k).image σ :=
        (hτ f).1.symm.trans (hfk ▸ (hτ k).1)
      have hr' : (Γ.r f).image σ = (Γ.r k).image σ :=
        (hτ f).2.symm.trans (hfk ▸ (hτ k).2)
      apply hinj
      refine Prod.ext ?_ ?_
      · simpa [Finset.image_image] using
          (congrArg (fun S : Finset V => S.image σ.symm) hs')
      · simpa [Finset.image_image] using
          (congrArg (fun S : Finset V => S.image σ.symm) hr')
    let τp : Equiv.Perm E :=
      Equiv.ofBijective τ ⟨hτinj, Finite.injective_iff_surjective.mp hτinj⟩
    have ha : (σ, τp) ∈ Γ.Aut := by
      intro f
      exact ⟨(hτ f).1.symm, (hτ f).2.symm⟩
    exact ⟨⟨(σ, τp), ha⟩, rfl⟩

  let Q (a : Γ.Aut) : B := P (ρ a)
  have hQ (a : Γ.Aut) : IsStarProjection (Q a) := hP (ρ a)
  have hQorth (a b : Γ.Aut) (hab : a ≠ b) : Q a * Q b = 0 :=
    horth (ρ a) (ρ b) fun h => hab (hρ h)
  have hQsum : ∑ a, Q a = 1 := by
    let T : Finset (Equiv.Perm V) := Finset.univ.image ρ
    have hT : (∑ σ ∈ T, P σ) = ∑ a, Q a := by
      change (∑ σ ∈ Finset.univ.image ρ, P σ) = ∑ a, P (ρ a)
      exact Finset.sum_image (fun a _ b _ hab => hρ hab)
    have hout (σ : Equiv.Perm V) (hσ : σ ∉ T) : P σ = 0 := by
      by_contra hn
      obtain ⟨a, ha⟩ := hsupp σ hn
      exact hσ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
    calc
      (∑ a, Q a) = ∑ σ ∈ T, P σ := hT.symm
      _ = ∑ σ, P σ :=
        Finset.sum_subset (Finset.subset_univ T) fun σ _ hσ => hout σ hσ
      _ = 1 := hsum

  let φ : (Γ.Aut → ℂ) →⋆ₐ[ℂ] B := ofProjections Q hQ hQorth hQsum
  have hφV (v x : V) : φ (Γ.autV v x) = qV v x := by
    calc
      φ (Γ.autV v x) = ∑ a, qV v x * Q a := by
        change ofProjections Q hQ hQorth hQsum (Γ.autV v x) = _
        rw [ofProjections_apply]
        apply Finset.sum_congr rfl
        intro a _
        change (if v = ρ a x then (1 : ℂ) else 0) • P (ρ a) =
          qV v x * P (ρ a)
        rw [hPV]
        by_cases h : v = ρ a x <;> simp [h]
      _ = qV v x := by rw [← Finset.mul_sum, hQsum, mul_one]
  have hφE (e f : E) : φ (Γ.autE e f) = qE e f := by
    calc
      φ (Γ.autE e f) = ∑ a, qE e f * Q a := by
        change ofProjections Q hQ hQorth hQsum (Γ.autE e f) = _
        rw [ofProjections_apply]
        apply Finset.sum_congr rfl
        intro a _
        change (if e = a.1.2 f then (1 : ℂ) else 0) • P (ρ a) =
          qE e f * P (ρ a)
        have hiff : e = a.1.2 f ↔ M (ρ a) e f := by
          constructor
          · intro he
            rw [he]
            exact hAut a f
          · intro hm
            exact hmatch (ρ a) e (a.1.2 f) f hm (hAut a f)
        rw [hedge]
        by_cases he : e = a.1.2 f
        · rw [if_pos he, if_pos (hiff.mp he), one_smul]
        · rw [if_neg he, if_neg (fun hm => he (hiff.mpr hm)), zero_smul]
      _ = qE e f := by rw [← Finset.mul_sum, hQsum, mul_one]

  refine ⟨φ, ⟨hφV, hφE⟩, ?_⟩
  intro ψ hψ
  have htop := adjoin_permMat_eq_top ρ hρ
  have hagree : Set.EqOn ψ φ {a : Γ.Aut → ℂ | ∃ i j, a = permMat ρ i j} := by
    rintro a ⟨i, j, rfl⟩
    change ψ (Γ.autV i j) = φ (Γ.autV i j)
    exact (hψ.1 i j).trans (hφV i j).symm
  exact StarAlgHom.ext_of_adjoin_eq_top htop hagree

/-- Clause (i) of `GeneralAnswer`. -/
theorem isUniversal_aut {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (Γ : Hypergraph V E) (hinj : Function.Injective fun e => (Γ.s e, Γ.r e))
    (hpairs : ∀ x y : V, ∃ e, Γ.s e = {x} ∧ Γ.r e = {y}) :
    Γ.IsUniversal.{u, w} Γ.autV Γ.autE :=
  isUniversal_aut_of_edge Γ hinj fun B _ qV qE h =>
    have hc := Γ.classicalSolutions hinj hpairs B qV qE h
    ⟨hc.1, hc.2.1, h.source_sum_mul_edge, h.range_sum_mul_edge⟩

end Faross
