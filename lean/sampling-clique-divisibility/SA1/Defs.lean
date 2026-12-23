import SA1.Statement
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

namespace SA1

/-- The idempotent with frequency set `J`: the inverse Fourier transform of its indicator. -/
noncomputable def idem {N : ℕ} [NeZero N] (J : Finset (ZMod N)) (t : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * ∑ a ∈ J, ZMod.stdAddChar (a * t)

/-- The box `F` in `ZMod 900`: low digits at 4 and 9, high digit at 25. -/
def InF (x : ℕ) : Prop := x % 4 < 2 ∧ x % 9 < 3 ∧ x % 5 = 0

/-- The box `E` in `ZMod 900`: high digits at 4 and 9, low digit at 25. -/
def InE (x : ℕ) : Prop := x % 2 = 0 ∧ x % 3 = 0 ∧ x % 25 < 5

instance : DecidablePred InF := fun x =>
  inferInstanceAs (Decidable (x % 4 < 2 ∧ x % 9 < 3 ∧ x % 5 = 0))

instance : DecidablePred InE := fun x =>
  inferInstanceAs (Decidable (x % 2 = 0 ∧ x % 3 = 0 ∧ x % 25 < 5))

/-- The 60 frequencies `2F ∪ (1 + 2E)` in `ZMod 1800`. -/
def mask : Finset (ZMod 1800) :=
  Finset.univ.filter fun a => (a.val % 2 = 0 ∧ InF (a.val / 2)) ∨ (a.val % 2 = 1 ∧ InE (a.val / 2))

/-- `F`-sum vanishes at `a`. -/
def ZeroF (a : ℕ) : Prop := a % 4 = 2 ∨ (a % 3 = 0 ∧ a % 9 ≠ 0) ∨ a % 5 ≠ 0

/-- `E`-sum vanishes at `a`. -/
def ZeroE (a : ℕ) : Prop := a % 2 = 1 ∨ a % 3 ≠ 0 ∨ (a % 5 = 0 ∧ a % 25 ≠ 0)

instance : DecidablePred ZeroF := fun a =>
  inferInstanceAs (Decidable (a % 4 = 2 ∨ (a % 3 = 0 ∧ a % 9 ≠ 0) ∨ a % 5 ≠ 0))

instance : DecidablePred ZeroE := fun a =>
  inferInstanceAs (Decidable (a % 2 = 1 ∨ a % 3 ≠ 0 ∨ (a % 5 = 0 ∧ a % 25 ≠ 0)))

end SA1
