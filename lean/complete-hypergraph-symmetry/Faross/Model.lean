import Faross.Statement

/-! A universal model of `C(Aut⁺(Γ))` carries the quantum group structure of a finite group. -/

namespace Faross

universe u w

open scoped TensorProduct

/-- Any universal model of `C(Aut⁺(Γ))` carries the quantum group structure of a finite group `G`
as soon as `C(G)`, with block diagonal canonical matrix, is itself universal. -/
theorem autPlusIso_of_isUniversal {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (Γ : Hypergraph V E) {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    {n : Type u} [Fintype n] [DecidableEq n] (H : MatrixQG (G → ℂ) n) (hΔ : H.Δ = groupComul)
    (ρ : G →* Equiv.Perm (V ⊕ E)) (hρ : Function.Injective ρ)
    (cV : Matrix V V (G → ℂ)) (cE : Matrix E E (G → ℂ))
    (hblock : permMat ρ = Matrix.fromBlocks cV 0 0 cE)
    (huniv : Γ.IsUniversal.{u, u} cV cE) : Γ.AutPlusIso H cV cE := by
  unfold Hypergraph.AutPlusIso
  intro A _ uV uE huA
  obtain ⟨φ, hφ, _⟩ := huniv.2 A uV uE huA.1
  obtain ⟨ψ, hψ, _⟩ := huA.2 (G → ℂ) cV cE huniv.1
  have hleftHom : ψ.comp φ = StarAlgHom.id ℂ (G → ℂ) := by
    obtain ⟨f, _, hf⟩ := huniv.2 (G → ℂ) cV cE huniv.1
    have hc : ψ.comp φ = f := hf _ ⟨by
      intro x y
      change ψ (φ (cV x y)) = cV x y
      rw [hφ.1 x y, hψ.1 x y], by
      intro x y
      change ψ (φ (cE x y)) = cE x y
      rw [hφ.2 x y, hψ.2 x y]⟩
    have hi : StarAlgHom.id ℂ (G → ℂ) = f :=
      hf _ ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    exact hc.trans hi.symm
  have hrightHom : φ.comp ψ = StarAlgHom.id ℂ A := by
    obtain ⟨f, _, hf⟩ := huA.2 A uV uE huA.1
    have hc : φ.comp ψ = f := hf _ ⟨by
      intro x y
      change φ (ψ (uV x y)) = uV x y
      rw [hψ.1 x y, hφ.1 x y], by
      intro x y
      change φ (ψ (uE x y)) = uE x y
      rw [hψ.2 x y, hφ.2 x y]⟩
    have hi : StarAlgHom.id ℂ A = f :=
      hf _ ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    exact hc.trans hi.symm
  have hleft (x : G → ℂ) : ψ (φ x) = x :=
    congrArg (fun f : (G → ℂ) →⋆ₐ[ℂ] (G → ℂ) => f x) hleftHom
  have hright (a : A) : φ (ψ a) = a :=
    congrArg (fun f : A →⋆ₐ[ℂ] A => f a) hrightHom
  let e : (G → ℂ) ≃⋆ₐ[ℂ] A := StarAlgEquiv.ofBijective φ
    ⟨fun x y h => (hleft x).symm.trans ((congrArg (fun a : A => ψ a) h).trans (hleft y)),
      fun a => ⟨ψ a, hright a⟩⟩
  have heV (x y : V) : e (cV x y) = uV x y := hφ.1 x y
  have heE (x y : E) : e (cE x y) = uE x y := hφ.2 x y
  have hinv (a : A) : ψ a = e.symm a := by
    apply e.injective
    exact (hright a).trans (e.apply_symm_apply a).symm

  let m : Matrix (V ⊕ E) (V ⊕ E) A := Matrix.fromBlocks uV 0 0 uE
  have hm (i j : V ⊕ E) : e (permMat ρ i j) = m i j := by
    rw [hblock]
    cases i <;> cases j <;> simp [m, Matrix.fromBlocks, heV, heE]

  -- Expand functions in the point masses supplied by the faithful permutation action.
  have hexpand (f : G → ℂ) :
      f = ∑ g, f g • ∏ j, permMat ρ (ρ g j) j := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, Finset.prod_apply, permMat, smul_eq_mul]
    rw [Finset.sum_eq_single x]
    · simp
    · intro g _ hg
      have hd : ∃ j, ρ g j ≠ ρ x j := by
        by_contra hcon
        push Not at hcon
        exact hg (hρ (Equiv.ext hcon))
      obtain ⟨j, hj⟩ := hd
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]
    · simp
  let S : StarSubalgebra ℂ A := StarAlgebra.adjoin ℂ {a : A | ∃ i j, a = m i j}
  have hmem (i j : V ⊕ E) : m i j ∈ S :=
    StarAlgebra.subset_adjoin ℂ _ ⟨i, j, rfl⟩
  have hgen : S = ⊤ := by
    apply top_le_iff.mp
    intro a _
    obtain ⟨f, rfl⟩ : ∃ f, e f = a := e.surjective a
    have hprod (g : G) (s : Finset (V ⊕ E)) :
        e (∏ j ∈ s, permMat ρ (ρ g j) j) ∈ S := by
      induction s using Finset.induction_on with
      | empty =>
        simpa only [Finset.prod_empty, map_one] using one_mem S
      | @insert j s hj ih =>
        rw [Finset.prod_insert hj, map_mul, hm]
        exact S.mul_mem (hmem (ρ g j) j) ih
    rw [hexpand f, map_sum]
    exact sum_mem fun g _ => by
      rw [map_smul]
      exact SMulMemClass.smul_mem _ (hprod g Finset.univ)

  have hunit₁ : star m * m = 1 := by
    ext1 i j
    have h := congrArg
      (fun M : Matrix (V ⊕ E) (V ⊕ E) (G → ℂ) => e (M i j))
      (permMat_unitary ρ).1
    simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, map_sum, map_mul,
      map_star, apply_ite e, map_one, map_zero, hm] using h
  have hunit₂ : m * star m = 1 := by
    ext1 i j
    have h := congrArg
      (fun M : Matrix (V ⊕ E) (V ⊕ E) (G → ℂ) => e (M i j))
      (permMat_unitary ρ).2
    simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, map_sum, map_mul,
      map_star, apply_ite e, map_one, map_zero, hm] using h
  have hstar : m.map star = m := by
    ext1 i j
    change star (m i j) = m i j
    rw [← hm i j, ← map_star, (permMat_magic ρ).selfAdjoint i j]

  -- Transport the comultiplication through the tensor map induced by `e`.
  let F₀ : (G → ℂ) ⊗[ℂ] (G → ℂ) →ₐ[ℂ] A ⊗[ℂ] A :=
    Algebra.TensorProduct.map (e : (G → ℂ) →ₐ[ℂ] A) (e : (G → ℂ) →ₐ[ℂ] A)
  have hF₀ (x y : G → ℂ) : F₀ (x ⊗ₜ[ℂ] y) = e x ⊗ₜ[ℂ] e y := by
    dsimp only [F₀]
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  let F : (G → ℂ) ⊗[ℂ] (G → ℂ) →⋆ₐ[ℂ] A ⊗[ℂ] A :=
    { toFun := F₀
      map_one' := map_one F₀
      map_mul' := map_mul F₀
      map_zero' := map_zero F₀
      map_add' := map_add F₀
      commutes' := F₀.commutes
      map_star' := by
        intro t
        induction t with
        | zero => simp
        | tmul x y => simp only [TensorProduct.star_tmul, hF₀, map_star]
        | add x y hx hy => rw [star_add, map_add, map_add, star_add, hx, hy] }
  have hF (x y : G → ℂ) : F (x ⊗ₜ[ℂ] y) = e x ⊗ₜ[ℂ] e y := hF₀ x y
  let d : A →⋆ₐ[ℂ] A ⊗[ℂ] A := F.comp (groupComul.comp ψ)
  have hd (a : A) : d a = F (groupComul (e.symm a)) := by
    change F (groupComul (ψ a)) = _
    rw [hinv a]
  have hdmat (i j : V ⊕ E) : d (m i j) = ∑ k, m i k ⊗ₜ[ℂ] m k j := by
    rw [hd, ← hm i j, e.symm_apply_apply, groupComul_permMat, map_sum]
    simp only [hF, hm]
  let Q : MatrixQG A (V ⊕ E) :=
    { mat := m
      generates := by
        change S.topologicalClosure = ⊤
        exact top_le_iff.mp (hgen.symm.le.trans (StarSubalgebra.le_topologicalClosure S))
      unitary := Unitary.mem_iff.mpr ⟨hunit₁, hunit₂⟩
      conj_invertible := by
        rw [hstar]
        exact ⟨⟨m, star m, hunit₂, hunit₁⟩, rfl⟩
      Δ := d
      Δ_mat := hdmat }

  refine ⟨Q, rfl, ?_, ?_⟩
  · intro Q' hQ'
    have hentry (i j : V ⊕ E) : Q'.Δ (m i j) = d (m i j) := by
      calc
        Q'.Δ (m i j) = ∑ k, m i k ⊗ₜ[ℂ] m k j := by
          simpa only [hQ'] using Q'.Δ_mat i j
        _ = d (m i j) := (hdmat i j).symm
    have hcomp : Q'.Δ = d := by
      have hprod (g : G) (s : Finset (V ⊕ E)) :
          Q'.Δ (e (∏ j ∈ s, permMat ρ (ρ g j) j)) =
            d (e (∏ j ∈ s, permMat ρ (ρ g j) j)) := by
        induction s using Finset.induction_on with
        | empty => simp only [Finset.prod_empty, map_one]
        | @insert j s hj ih =>
          simp only [Finset.prod_insert hj, map_mul, hm, hentry, ih]
      apply DFunLike.ext
      intro a
      obtain ⟨f, rfl⟩ : ∃ f, e f = a := e.surjective a
      rw [hexpand f]
      simp only [map_sum, map_smul, hprod]
    have hdet (P R : MatrixQG A (V ⊕ E)) :
        P.mat = R.mat → P.Δ = R.Δ → P = R := by
      rcases P with ⟨m₁, g₁, u₁, c₁, d₁, p₁⟩
      rcases R with ⟨m₂, g₂, u₂, c₂, d₂, p₂⟩
      intro hmat hcomul
      change m₁ = m₂ at hmat
      change d₁ = d₂ at hcomul
      subst m₂
      subst d₂
      rfl
    exact hdet Q' Q hQ' hcomp
  · let B : A ⊗[ℂ] A →ₐ[ℂ] (G → ℂ) ⊗[ℂ] (G → ℂ) :=
      Algebra.TensorProduct.map (e.symm : A →ₐ[ℂ] (G → ℂ)) (e.symm : A →ₐ[ℂ] (G → ℂ))
    have hBF (t : (G → ℂ) ⊗[ℂ] (G → ℂ)) : B (F t) = t := by
      induction t with
      | zero => simp only [map_zero]
      | tmul x y =>
        rw [hF]
        dsimp only [B]
        rw [Algebra.TensorProduct.map_tmul]
        change e.symm (e x) ⊗ₜ[ℂ] e.symm (e y) = x ⊗ₜ[ℂ] y
        simp only [e.symm_apply_apply]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    refine ⟨{ toEquiv := e.symm, comul := ?_ }, ?_, ?_⟩
    · intro a
      change B (d a) = H.Δ (e.symm a)
      rw [hd, hBF, hΔ]
    · intro x y
      change e.symm (uV x y) = cV x y
      rw [← heV x y, e.symm_apply_apply]
    · intro x y
      change e.symm (uE x y) = cE x y
      rw [← heE x y, e.symm_apply_apply]

end Faross
