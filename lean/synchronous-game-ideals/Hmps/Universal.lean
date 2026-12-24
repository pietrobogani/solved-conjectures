import Hmps.Defs
import Hmps.Colouring

/-!
Obligation O4: the universal property of `ℂ[F(I, m)]`. Rows of orthogonal projections summing
to `1` in a complex `*`-algebra come from a unital `*`-homomorphism sending `e_{v,a}` to them.
-/

namespace Hmps.Published

variable {I : Type*} {m : ℕ} [NeZero m] {B : Type*} [Ring B] [Algebra ℂ B]

section Row

variable {q : Fin m → B}

/-- `Σ_a f(a) q_a` multiplies pointwise when the `q_a` are orthogonal idempotents. -/
theorem row_mul (hidem : ∀ a, q a * q a = q a) (horth : ∀ a b, a ≠ b → q a * q b = 0)
    (f g : Fin m → ℂ) :
    (∑ a, f a • q a) * (∑ a, g a • q a) = ∑ a, (f a * g a) • q a := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single a]
  · rw [smul_mul_smul_comm, hidem]
  · intro b _ hb
    rw [smul_mul_smul_comm, horth a b hb.symm, smul_zero]
  · intro h; exact absurd (Finset.mem_univ a) h

theorem row_pow (hidem : ∀ a, q a * q a = q a) (horth : ∀ a b, a ≠ b → q a * q b = 0)
    (hsum : ∑ a, q a = 1) (f : Fin m → ℂ) (k : ℕ) :
    (∑ a, f a • q a) ^ k = ∑ a, (f a ^ k) • q a := by
  induction k with
  | zero => simp [hsum]
  | succ k ih => simp only [pow_succ, ih, row_mul hidem horth]

/-- The unitary `U = Σ_a ω^a q_a`. -/
noncomputable def rowUnitary (q : Fin m → B) : B := ∑ a : Fin m, omega m ^ (a : ℕ) • q a

theorem rowUnitary_pow_m (hidem : ∀ a, q a * q a = q a) (horth : ∀ a b, a ≠ b → q a * q b = 0)
    (hsum : ∑ a, q a = 1) : rowUnitary q ^ m = 1 := by
  rw [rowUnitary, row_pow hidem horth hsum, ← hsum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← pow_mul, mul_comm, pow_mul, omega_prim.pow_eq_one, one_pow, one_smul]

theorem rowUnitary_mem_unitary [StarRing B] [StarModule ℂ B] (hsa : ∀ a, star (q a) = q a)
    (hidem : ∀ a, q a * q a = q a) (horth : ∀ a b, a ≠ b → q a * q b = 0)
    (hsum : ∑ a, q a = 1) : rowUnitary q ∈ unitary B := by
  have hω : omega m ≠ 0 := omega_prim.ne_zero (NeZero.ne m)
  have hs : star (rowUnitary q) = ∑ a : Fin m, (omega m ^ (a : ℕ))⁻¹ • q a := by
    rw [rowUnitary, star_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [star_smul, hsa, star_pow, star_omega, inv_pow]
  rw [Unitary.mem_iff, hs, rowUnitary, row_mul hidem horth, row_mul hidem horth]
  constructor <;>
  · rw [← hsum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [hω]

/-- The representation `k ↦ U^k` of the cyclic group of order `m`. -/
noncomputable def cyclicHom (U : B) (hU : U ^ m = 1) : Multiplicative (ZMod m) →* B where
  toFun x := U ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ hU, pow_add]

theorem cyclicHom_one (U : B) (hU : U ^ m = 1) :
    cyclicHom U hU (Multiplicative.ofAdd (1 : ZMod m)) = U := by
  change U ^ (1 : ZMod m).val = U
  rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hU, pow_one]

/-- The scalar Fourier identity behind formula (3.1). -/
theorem average_root (a b : Fin m) :
    (1 / m : ℂ) * ∑ k ∈ Finset.range m, ((omega m ^ (a : ℕ))⁻¹ * omega m ^ (b : ℕ)) ^ k =
      if b = a then 1 else 0 := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hω : omega m ≠ 0 := omega_prim.ne_zero (NeZero.ne m)
  have hz : (omega m ^ (a : ℕ))⁻¹ * omega m ^ (b : ℕ) = omega m ^ ((b : ℤ) - (a : ℤ)) := by
    rw [zpow_sub₀ hω, zpow_natCast, zpow_natCast, div_eq_mul_inv, mul_comm]
  have hdvd : (m : ℤ) ∣ (b : ℤ) - (a : ℤ) ↔ b = a := by
    constructor
    · intro h
      have ha := a.isLt
      have hb := b.isLt
      have h0 := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩)
      exact Fin.ext (by omega)
    · rintro rfl; simp
  rw [hz, ← Fin.sum_univ_eq_sum_range fun k => (omega m ^ ((b : ℤ) - (a : ℤ))) ^ k, sum_root]
  by_cases h : b = a
  · rw [if_pos (hdvd.2 h), if_pos h, one_div, inv_mul_cancel₀ hm]
  · rw [if_neg (mt hdvd.1 h), if_neg h, mul_zero]

/-- Formula (3.1) applied to `U` gives back the projections. -/
theorem average_rowUnitary (hidem : ∀ a, q a * q a = q a)
    (horth : ∀ a b, a ≠ b → q a * q b = 0) (hsum : ∑ a, q a = 1) (a : Fin m) :
    (1 / m : ℂ) • ∑ k ∈ Finset.range m, ((omega m)⁻¹ ^ (a : ℕ) • rowUnitary q) ^ k = q a := by
  have h (k : ℕ) : ((omega m)⁻¹ ^ (a : ℕ) • rowUnitary q) ^ k =
      ∑ b : Fin m, (((omega m ^ (a : ℕ))⁻¹ * omega m ^ (b : ℕ)) ^ k) • q b := by
    rw [smul_pow, rowUnitary, row_pow hidem horth hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_smul, mul_pow, inv_pow (omega m)]
  simp only [h]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rw [Finset.smul_sum]
  simp only [smul_smul, average_root, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq' Finset.univ a q, if_pos (Finset.mem_univ a)]

end Row

variable [StarRing B] [StarModule ℂ B]

/-- **Universal property** of `ℂ[F(I, m)]`. -/
theorem exists_starAlgHom (p : I → Fin m → B) (hsa : ∀ v a, star (p v a) = p v a)
    (hidem : ∀ v a, p v a * p v a = p v a) (horth : ∀ v a b, a ≠ b → p v a * p v b = 0)
    (hsum : ∀ v, ∑ a, p v a = 1) :
    ∃ ρ : Alg I m →⋆ₐ[ℂ] B, ∀ v a, ρ (e v a) = p v a := by
  have hm (v : I) : rowUnitary (p v) ^ m = 1 := rowUnitary_pow_m (hidem v) (horth v) (hsum v)
  have hU (v : I) : rowUnitary (p v) ∈ unitary B :=
    rowUnitary_mem_unitary (hsa v) (hidem v) (horth v) (hsum v)
  let φ : FreeProd I m →* B := Monoid.CoprodI.lift fun v => cyclicHom (rowUnitary (p v)) (hm v)
  have hφ (g : FreeProd I m) : φ g ∈ unitary B := by
    induction g using Monoid.CoprodI.induction_on with
    | one => rw [map_one]; exact one_mem _
    | of i x =>
      simp only [φ, Monoid.CoprodI.lift_of]
      exact pow_mem (hU i) _
    | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy
  have hstar (g : FreeProd I m) : star (φ g) = φ g⁻¹ := by
    have h1 : φ g * φ g⁻¹ = 1 := by rw [← map_mul]; simp
    calc star (φ g) = star (φ g) * (φ g * φ g⁻¹) := by rw [h1, mul_one]
      _ = φ g⁻¹ := by rw [← mul_assoc, Unitary.star_mul_self_of_mem (hφ g), one_mul]
  let ρ₀ : Alg I m →ₐ[ℂ] B := MonoidAlgebra.lift ℂ B (FreeProd I m) φ
  have hρ (f : Alg I m) : ρ₀ (star f) = star (ρ₀ f) := by
    induction f using MonoidAlgebra.induction_linear with
    | zero => rw [star_zero, map_zero, star_zero]
    | add f g hf hg => rw [star_add, map_add, hf, hg, map_add, star_add]
    | single g c =>
      simp only [ρ₀, star_single, MonoidAlgebra.lift_single, star_smul, hstar, RCLike.star_def]
  refine ⟨{ ρ₀ with map_star' := hρ }, fun v a => ?_⟩
  change ρ₀ (e v a) = p v a
  have hu : ρ₀ (u v) = rowUnitary (p v) := by
    have : ρ₀ (u v) = φ (gen v) := MonoidAlgebra.lift_of φ (gen v)
    rw [this]
    simp only [φ, gen, Monoid.CoprodI.lift_of]
    exact cyclicHom_one _ _
  rw [e]
  simp only [map_smul, map_sum, map_pow, hu]
  exact average_rowUnitary (hidem v) (horth v) (hsum v) a

/-- A self-adjoint quantum 3-colouring of the graph gives a representation of the game. -/
theorem exists_hom_of_colouring (p : Fin 99 → Fin 3 → B)
    (hp : IsQuantumColouring Hmps.graph p) (hsa : ∀ v a, star (p v a) = p v a) :
    ∃ ρ : Alg (Fin 99) 3 →⋆ₐ[ℂ] B, (∀ v a, ρ (e v a) = p v a) ∧ ∀ x ∈ game.ideal, ρ x = 0 := by
  obtain ⟨ρ, hρ⟩ := exists_starAlgHom p hsa hp.idem hp.orth hp.sum_one
  refine ⟨ρ, hρ, game.map_eq_zero ρ fun v w a b h => ?_⟩
  rw [map_mul, hρ, hρ]
  simp only [game, colouringGame, Bool.not_eq_false', decide_eq_true_eq] at h
  rcases h with ⟨hadj, rfl⟩ | ⟨rfl, hab⟩
  · exact hp.edge _ _ _ hadj
  · exact hp.orth _ _ _ hab

end Hmps.Published
