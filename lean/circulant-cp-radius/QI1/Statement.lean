import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace QI1

variable {d : ℕ} [NeZero d]

def angle (k j : ZMod d) : ℝ :=
  2 * Real.pi * (k.val : ℝ) * (j.val : ℝ) / (d : ℝ)

def DNN (a : ZMod d → ℝ) : Prop :=
  (∀ j, 0 ≤ a j) ∧
  ∀ k : ZMod d,
    (∑ j, a j * Real.sin (angle k j)) = 0 ∧
    0 ≤ ∑ j, a j * Real.cos (angle k j)

def CP (a : ZMod d → ℝ) : Prop :=
  ∃ (m : ℕ) (u : Fin m → ZMod d → ℝ),
    (∀ t j, 0 ≤ u t j) ∧
    ∀ i, a i = ∑ t, ∑ j : ZMod d, u t j * u t (j + i)

def sqDistance (a : ZMod d → ℝ) : ℝ :=
  ∑ j, (a j - 1) ^ 2

def admissible (d : ℕ) [NeZero d] (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ a : ZMod d → ℝ, a 0 = 1 → DNN a → sqDistance a ≤ r ^ 2 → CP a

def Solves (rho : ℕ → ℝ) : Prop :=
  ∀ (d : ℕ) [NeZero d], 5 ≤ d →
    admissible d (rho d) ∧
    ∀ s : ℝ, rho d < s →
      ∃ a : ZMod d → ℝ, a 0 = 1 ∧ DNN a ∧ sqDistance a ≤ s ^ 2 ∧ ¬ CP a

end QI1
