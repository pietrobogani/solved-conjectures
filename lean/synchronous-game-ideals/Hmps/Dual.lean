import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Obligation O5: dual numbers with `(a + εb)⋆ = a⋆ + εb⋆`, and heredity of the kernel of a
unital `*`-homomorphism into dual numbers over a complex matrix algebra. -/

namespace Hmps

open TrivSqZeroExt Matrix
open scoped NNReal ComplexOrder MatrixOrder

section Star

variable {M : Type*} [Ring M] [StarRing M]

instance : Star (DualNumber M) := ⟨fun x => inl (star x.fst) + inr (star x.snd)⟩

@[simp] lemma fst_star (x : DualNumber M) : (star x).fst = star x.fst := by
  show (inl (star x.fst) + inr (star x.snd) : DualNumber M).fst = _
  simp

@[simp] lemma snd_star (x : DualNumber M) : (star x).snd = star x.snd := by
  show (inl (star x.fst) + inr (star x.snd) : DualNumber M).snd = _
  simp

instance : StarRing (DualNumber M) where
  star_involutive x := by ext <;> simp
  star_mul x y := by
    ext
    · simp
    · simp [add_comm]
  star_add x y := by ext <;> simp

instance [Algebra ℂ M] [StarModule ℂ M] : StarModule ℂ (DualNumber M) where
  star_smul c x := by ext <;> simp

/-- The constant part, as a unital `*`-homomorphism. -/
def dualFst [Algebra ℂ M] : DualNumber M →⋆ₐ[ℂ] M :=
  { TrivSqZeroExt.fstHom ℂ M M with
    map_star' := fun x => fst_star x }

@[simp] lemma dualFst_apply [Algebra ℂ M] (x : DualNumber M) : dualFst x = x.fst := rfl

end Star

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Elements with positive semidefinite constant part which vanish when that part does. -/
def K (y : DualNumber (Matrix n n ℂ)) : Prop :=
  y.fst.PosSemidef ∧ (y.fst = 0 → y = 0)

lemma K_star_mul_self (y : DualNumber (Matrix n n ℂ)) : K (star y * y) := by
  have hf : (star y * y).fst = y.fstᴴ * y.fst := by
    rw [TrivSqZeroExt.fst_mul, fst_star, star_eq_conjTranspose]
  refine ⟨hf ▸ posSemidef_conjTranspose_mul_self _, fun h => ?_⟩
  have h0 : y.fst = 0 := conjTranspose_mul_self_eq_zero.mp (hf ▸ h)
  ext1
  · rw [h, TrivSqZeroExt.fst_zero]
  · simp [h0]

omit [DecidableEq n] [Fintype n] in
lemma PosSemidef.eq_zero_of_add {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : A + B = 0) : A = 0 :=
  ((add_eq_zero_iff_of_nonneg hA.nonneg hB.nonneg).mp h).1

omit [DecidableEq n] [Fintype n] in
lemma K_zero : K (0 : DualNumber (Matrix n n ℂ)) :=
  ⟨by simpa using PosSemidef.zero, fun _ => rfl⟩

omit [DecidableEq n] [Fintype n] in
lemma K_add {x y : DualNumber (Matrix n n ℂ)} (hx : K x) (hy : K y) : K (x + y) := by
  refine ⟨by simpa using hx.1.add hy.1, fun h => ?_⟩
  rw [TrivSqZeroExt.fst_add] at h
  have h1 : x.fst = 0 := PosSemidef.eq_zero_of_add hx.1 hy.1 h
  have h2 : y.fst = 0 := PosSemidef.eq_zero_of_add hy.1 hx.1 (by rwa [add_comm])
  rw [hx.2 h1, hy.2 h2, add_zero]

omit [DecidableEq n] [Fintype n] in
lemma coe_smul_dual (r : ℝ≥0) (x : DualNumber (Matrix n n ℂ)) : ((r : ℝ) : ℂ) • x = r • x := by
  rw [NNReal.smul_def]
  exact Complex.coe_smul _ _

omit [DecidableEq n] [Fintype n] in
lemma K_smul (r : ℝ≥0) {x : DualNumber (Matrix n n ℂ)} (hx : K x) : K (r • x) := by
  rw [← coe_smul_dual]
  have h0 : (0 : ℂ) ≤ ((r : ℝ) : ℂ) := by exact_mod_cast r.2
  refine ⟨by rw [TrivSqZeroExt.fst_smul]; exact hx.1.smul h0, fun h => ?_⟩
  rw [TrivSqZeroExt.fst_smul, smul_eq_zero] at h
  rcases h with h | h
  · rw [h, zero_smul]
  · rw [hx.2 h, smul_zero]

omit [DecidableEq n] [Fintype n] in
lemma eq_zero_of_K_of_K_neg {x : DualNumber (Matrix n n ℂ)} (hx : K x) (hnx : K (-x)) :
    x = 0 :=
  hx.2 (PosSemidef.eq_zero_of_add hx.1 hnx.1 (by simp))

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

lemma K_of_mem_span (ρ : A →⋆ₐ[ℂ] DualNumber (Matrix n n ℂ)) {p : A}
    (hp : p ∈ Submodule.span ℝ≥0 (Set.range fun f : A => star f * f)) : K (ρ p) := by
  induction hp using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨f, rfl⟩ := ha
    rw [map_mul, map_star]
    exact K_star_mul_self _
  | zero => rw [map_zero]; exact K_zero
  | add a b _ _ ha hb => rw [map_add]; exact K_add ha hb
  | smul r a _ ha =>
    have : ρ (r • a) = r • ρ a := by
      rw [NNReal.smul_def, ← Complex.coe_smul, map_smul, coe_smul_dual]
    rw [this]; exact K_smul r ha

/-- The kernel of a unital `*`-homomorphism into dual matrices is hereditary for the cone of
nonnegative combinations of hermitian squares. -/
theorem ker_hereditary_span (ρ : A →⋆ₐ[ℂ] DualNumber (Matrix n n ℂ)) {p q : A}
    (hp : p ∈ Submodule.span ℝ≥0 (Set.range fun f : A => star f * f))
    (hqp : q - p ∈ Submodule.span ℝ≥0 (Set.range fun f : A => star f * f))
    (hq : ρ q = 0) : ρ p = 0 := by
  have h := K_of_mem_span ρ hqp
  rw [map_sub, hq, zero_sub] at h
  exact eq_zero_of_K_of_K_neg (K_of_mem_span ρ hp) h

/-- The same for the cone of finite sums of hermitian squares. -/
theorem ker_hereditary (ρ : A →⋆ₐ[ℂ] DualNumber (Matrix n n ℂ)) {p q : A}
    (hp : p ∈ AddSubmonoid.closure (Set.range fun f : A => star f * f))
    (hqp : q - p ∈ AddSubmonoid.closure (Set.range fun f : A => star f * f))
    (hq : ρ q = 0) : ρ p = 0 := by
  have le : AddSubmonoid.closure (Set.range fun f : A => star f * f)
      ≤ (Submodule.span ℝ≥0 (Set.range fun f : A => star f * f)).toAddSubmonoid :=
    AddSubmonoid.closure_le.mpr Submodule.subset_span
  exact ker_hereditary_span ρ (le hp) (le hqp) hq

end Hmps
