import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace SA1

def IsCircularIdempotent {N : ℕ} [NeZero N] (h : ZMod N → ℂ) : Prop :=
  ∀ x : ZMod N, (∑ y : ZMod N, h y * h (x - y)) = h x

def IsDifferenceClique {N : ℕ} (h : ZMod N → ℂ) (S : Finset (ZMod N)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → h (x - y) = 0

def IsMaximumDifferenceClique {N : ℕ} (h : ZMod N → ℂ) (S : Finset (ZMod N)) : Prop :=
  IsDifferenceClique h S ∧ ∀ T : Finset (ZMod N), IsDifferenceClique h T → T.card ≤ S.card

/-- Siripuram, Wu and Osgood, IEEE Trans. Inform. Theory (2019), p. 8128, VII.A,
Conjecture 2 as printed. -/
def ConjectureTwo : Prop :=
  ∀ (N : ℕ) [NeZero N] (h : ZMod N → ℂ), IsCircularIdempotent h →
    ∀ S : Finset (ZMod N), IsMaximumDifferenceClique h S → S.card ∣ N

/-- Counterexample objective for SA-1. -/
def Disproof : Prop := ¬ ConjectureTwo

end SA1

