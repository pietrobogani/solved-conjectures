import Faross.ClassicalQG
import Faross.Magic

/-!
# Magic unitaries with commuting entries

A magic unitary over `V` with commuting entries in a unital C⋆-algebra comes from `C(S_V)` by
exactly one unital ⋆-homomorphism.
-/

namespace Faross

private theorem permMat_expand {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {n : Type*} [Fintype n] [DecidableEq n] (ρ : G →* Equiv.Perm n)
    (hρ : Function.Injective ρ) (f : G → ℂ) :
    f = ∑ g, f g • ∏ j, permMat ρ (ρ g j) j := by
  ext x
  simp only [Finset.sum_apply, Pi.smul_apply, Finset.prod_apply, permMat, smul_eq_mul]
  rw [Finset.sum_eq_single x]
  · simp
  · intro g _ hg
    have h : ∃ j, ρ g j ≠ ρ x j := by
      by_contra hcon
      push Not at hcon
      exact hg (hρ (Equiv.ext hcon))
    obtain ⟨j, hj⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]
  · simp

/-- The entries of a faithful permutation representation generate `C(G)`. -/
theorem adjoin_permMat_eq_top {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*}
    [Fintype n] [DecidableEq n] (ρ : G →* Equiv.Perm n) (hρ : Function.Injective ρ) :
    StarAlgebra.adjoin ℂ {a : G → ℂ | ∃ i j, a = permMat ρ i j} = ⊤ := by
  refine top_le_iff.mp ?_
  intro f _
  rw [permMat_expand ρ hρ f]
  exact sum_mem fun g _ => SMulMemClass.smul_mem _ (prod_mem fun j _ =>
    StarAlgebra.subset_adjoin ℂ _ ⟨_, _, rfl⟩)

/-- Orthogonal projections summing to `1`, indexed by a finite type, give a representation of the
functions on that type. -/
noncomputable def ofProjections {G B : Type*} [Fintype G] [CStarAlgebra B] (P : G → B)
    (hP : ∀ g, IsStarProjection (P g)) (horth : ∀ g h, g ≠ h → P g * P h = 0)
    (hsum : ∑ g, P g = 1) : (G → ℂ) →⋆ₐ[ℂ] B where
  toFun f := ∑ g, f g • P g
  map_one' := by
    change (∑ g, (1 : ℂ) • P g) = 1
    simpa only [one_smul] using hsum
  map_mul' f k := by
    classical
    change (∑ g, (f g * k g) • P g) = (∑ g, f g • P g) * ∑ g, k g • P g
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single g]
    · have hg : P g * P g = P g := (hP g).isIdempotentElem
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hg]
      exact congrArg (· • P g) (mul_comm _ _)
    · intro j _ hj
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, horth g j hj.symm, smul_zero]
    · simp
  map_zero' := by
    change (∑ g, (0 : ℂ) • P g) = 0
    simp
  map_add' f k := by
    change (∑ g, (f g + k g) • P g) = (∑ g, f g • P g) + ∑ g, k g • P g
    simp only [add_smul, Finset.sum_add_distrib]
  commutes' c := by
    change (∑ g, c • P g) = algebraMap ℂ B c
    rw [← Finset.smul_sum, hsum, Algebra.smul_def, mul_one]
  map_star' f := by
    change (∑ g, star (f g) • P g) = star (∑ g, f g • P g)
    have hs (g : G) : star (P g) = P g := (hP g).isSelfAdjoint
    simp only [star_sum, star_smul, hs]

@[simp] theorem ofProjections_apply {G B : Type*} [Fintype G] [CStarAlgebra B] (P : G → B)
    (hP : ∀ g, IsStarProjection (P g)) (horth : ∀ g h, g ≠ h → P g * P h = 0)
    (hsum : ∑ g, P g = 1) (f : G → ℂ) : ofProjections P hP horth hsum f = ∑ g, f g • P g :=
  rfl

private theorem permProd_split {I R : Type*} [DecidableEq I] [CommMonoid R]
    (s : Finset I) {i : I} (hi : i ∈ s) (a : I → R) :
    (∏ j ∈ s, a j) = a i * ∏ j ∈ s.erase i, a j := by
  calc
    (∏ j ∈ s, a j) = ∏ j ∈ insert i (s.erase i), a j :=
      congrArg (fun t : Finset I => ∏ j ∈ t, a j) (Finset.insert_erase hi).symm
    _ = _ := by
      apply Finset.prod_insert
      simp

private theorem permProd_relations {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]
    (a : V → V → R) (ha : ∀ i j, a i j * a i j = a i j)
    (hrow : ∀ i j k, j ≠ k → a i j * a i k = 0)
    (hcol : ∀ i k j, i ≠ k → a i j * a k j = 0)
    (hcols : ∀ j, ∑ i, a i j = 1) :
    let T : Equiv.Perm V → R := fun σ => ∏ j, a (σ j) j
    (∀ σ, T σ * T σ = T σ) ∧ (∀ σ τ, σ ≠ τ → T σ * T τ = 0) ∧
      (∑ σ, T σ) = 1 ∧ ∀ i j σ, a i j * T σ = if i = σ j then T σ else 0 := by
  classical
  dsimp only
  have hvanish (f : V → V) (hf : ¬ Function.Injective f) : (∏ j, a (f j) j) = 0 := by
    unfold Function.Injective at hf
    push Not at hf
    obtain ⟨j, k, he, hne⟩ := hf
    have hk : k ∈ (Finset.univ : Finset V).erase j :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k⟩
    rw [permProd_split Finset.univ (Finset.mem_univ j) (fun l => a (f l) l),
      permProd_split (Finset.univ.erase j) hk (fun l => a (f l) l),
      ← mul_assoc, he, hrow (f k) j k hne, zero_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => ha (σ j) j
  · intro σ τ hστ
    have h : ∃ j, σ j ≠ τ j := by
      by_contra hn
      push Not at hn
      exact hστ (Equiv.ext hn)
    obtain ⟨j, hj⟩ := h
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hcol (σ j) (τ j) j hj)
  · calc
      (∑ σ : Equiv.Perm V, ∏ j, a (σ j) j) =
          ∑ f ∈ (Finset.univ : Finset (V → V)).filter Function.Injective,
            ∏ j, a (f j) j := by
        refine Finset.sum_bij (fun σ _ => (σ : V → V)) ?_ ?_ ?_ ?_
        · intro σ _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩
        · intro σ _ τ _ h
          exact Equiv.ext fun j => congrFun h j
        · intro f hf
          have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
          have hsurj : Function.Surjective f := Finite.surjective_of_injective hinj
          exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, Finset.mem_univ _, rfl⟩
        · intro σ _
          rfl
      _ = ∑ f : V → V, ∏ j, a (f j) j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hf : Function.Injective f
        · rw [if_pos hf]
        · rw [if_neg hf, hvanish f hf]
      _ = ∏ j, ∑ i, a i j := by
        exact (Fintype.prod_sum (fun j i => a i j)).symm
      _ = 1 := by simp only [hcols, Finset.prod_const_one]
  · intro i j σ
    rw [permProd_split Finset.univ (Finset.mem_univ j) (fun l => a (σ l) l), ← mul_assoc]
    by_cases h : i = σ j
    · subst i
      simp [ha]
    · rw [if_neg h, hcol i (σ j) j h, zero_mul]

/-- A magic unitary with commuting entries splits `1` into projections indexed by permutations. -/
theorem exists_permProj {V B : Type*} [Fintype V] [DecidableEq V] [CStarAlgebra B]
    (q : Matrix V V B) (hq : IsMagicUnitary q) (hc : ∀ i j k l, Commute (q i j) (q k l)) :
    ∃ P : Equiv.Perm V → B, (∀ σ, IsStarProjection (P σ)) ∧ (∀ σ τ, σ ≠ τ → P σ * P τ = 0) ∧
      ∑ σ, P σ = 1 ∧ ∀ i j σ, q i j * P σ = if i = σ j then P σ else 0 := by
  classical
  let S : Subring B :=
    { carrier := {x | ∀ y : B, (∀ i j : V, Commute y (q i j)) → Commute x y}
      zero_mem' := by
        intro y _
        change (0 : B) * y = y * 0
        rw [zero_mul, mul_zero]
      one_mem' := by
        intro y _
        change (1 : B) * y = y * 1
        rw [one_mul, mul_one]
      add_mem' := by
        intro x z hx hz y hy
        change (x + z) * y = y * (x + z)
        rw [add_mul, mul_add, (hx y hy).eq, (hz y hy).eq]
      mul_mem' := by
        intro x z hx hz y hy
        change (x * z) * y = y * (x * z)
        rw [mul_assoc, (hz y hy).eq, ← mul_assoc, (hx y hy).eq, mul_assoc]
      neg_mem' := by
        intro x hx y hy
        change (-x) * y = y * (-x)
        rw [neg_mul, mul_neg, (hx y hy).eq] }
  have hmem (i j : V) : q i j ∈ S := by
    change ∀ y : B, (∀ k l : V, Commute y (q k l)) → Commute (q i j) y
    intro y hy
    exact (hy i j).symm
  let : CommRing S :=
    { (inferInstance : Ring S) with
      mul_comm := by
        intro x y
        apply Subtype.ext
        change (x : B) * (y : B) = (y : B) * (x : B)
        exact (x.property (y : B) (fun i j => y.property (q i j) (hc i j))).eq }
  let a : V → V → S := fun i j => ⟨q i j, hmem i j⟩
  have hinj : Function.Injective (S.subtype : S → B) := Subtype.val_injective
  have hproj (i j : V) : IsStarProjection (q i j) :=
    ⟨hq.idem i j, hq.selfAdjoint i j⟩
  have ha (i j : V) : a i j * a i j = a i j :=
    hinj (hq.idem i j)
  have hrow (i j k : V) (h : j ≠ k) : a i j * a i k = 0 :=
    hinj (Faross.mul_eq_zero_of_sum_eq_one (hproj i) (hq.row_sum i) h)
  have hcol (i k j : V) (h : i ≠ k) : a i j * a k j = 0 :=
    hinj (Faross.mul_eq_zero_of_sum_eq_one (fun l => hproj l j) (hq.col_sum j) h)
  have hcols (j : V) : (∑ i, a i j) = 1 := by
    apply hinj
    rw [map_sum, map_one]
    exact hq.col_sum j
  obtain ⟨ht, horth, hsum, hact⟩ := permProd_relations a ha hrow hcol hcols
  have hstar (f : V → V) (s : Finset V) :
      star (S.subtype (∏ j ∈ s, a (f j) j)) = S.subtype (∏ j ∈ s, a (f j) j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      simp only [Finset.prod_insert hj, map_mul, star_mul, ih]
      change S.subtype (∏ k ∈ s, a (f k) k) * star (q (f j) j) =
        S.subtype (a (f j) j) * S.subtype (∏ k ∈ s, a (f k) k)
      rw [hq.selfAdjoint]
      exact congrArg S.subtype (mul_comm (∏ k ∈ s, a (f k) k) (a (f j) j))
  refine ⟨fun σ => S.subtype (∏ j, a (σ j) j), ?_, ?_, ?_, ?_⟩
  · intro σ
    exact ⟨congrArg S.subtype (ht σ), hstar σ Finset.univ⟩
  · intro σ τ h
    exact congrArg S.subtype (horth σ τ h)
  · rw [← map_sum, hsum, map_one]
  · intro i j σ
    have h := congrArg S.subtype (hact i j σ)
    by_cases hij : i = σ j
    · rw [if_pos hij] at h ⊢
      exact h
    · rw [if_neg hij, map_zero] at h
      rw [if_neg hij]
      exact h

/-- A magic unitary with commuting entries is the image of the generators of `C(S_V)` under
exactly one unital ⋆-homomorphism. -/
theorem lift_perm {V B : Type*} [Fintype V] [DecidableEq V] [CStarAlgebra B]
    (q : Matrix V V B) (hq : IsMagicUnitary q) (hc : ∀ i j k l, Commute (q i j) (q k l)) :
    ∃! φ : (Equiv.Perm V → ℂ) →⋆ₐ[ℂ] B, ∀ i j, φ (symV V i j) = q i j := by
  obtain ⟨P, hP, horth, hsum, hact⟩ := exists_permProj q hq hc
  let φ := ofProjections P hP horth hsum
  have hφ (i j : V) : φ (symV V i j) = q i j := by
    change (∑ σ, (if i = σ j then (1 : ℂ) else 0) • P σ) = q i j
    calc
      _ = ∑ σ, q i j * P σ := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [hact]
        by_cases h : i = σ j <;> simp [h]
      _ = q i j := by rw [← Finset.mul_sum, hsum, mul_one]
  refine ⟨φ, hφ, ?_⟩
  intro ψ hψ
  let ρ := MonoidHom.id (Equiv.Perm V)
  have hψ' (i j : V) : ψ (permMat ρ i j) = q i j := hψ i j
  have hφ' (i j : V) : φ (permMat ρ i j) = q i j := hφ i j
  exact StarAlgHom.ext_of_adjoin_eq_top (adjoin_permMat_eq_top ρ Function.injective_id)
    (by rintro _ ⟨i, j, rfl⟩; rw [hψ', hφ'])

end Faross
