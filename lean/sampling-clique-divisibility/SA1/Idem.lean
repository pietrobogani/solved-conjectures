import SA1.Defs
import Mathlib.Tactic.Ring

namespace SA1

theorem idem_isCircularIdempotent {N : ℕ} [NeZero N] (J : Finset (ZMod N)) :
    IsCircularIdempotent (idem J) := by
  intro x
  let c : ℂ := (N : ℂ)⁻¹
  let e : ZMod N → ℂ := ZMod.stdAddChar
  change
    (∑ y : ZMod N,
      (c * (∑ a ∈ J, e (a * y))) * (c * (∑ b ∈ J, e (b * (x - y))))) =
      c * (∑ a ∈ J, e (a * x))
  have hchar (a b y : ZMod N) :
      e (a * y) * e (b * (x - y)) =
        e (b * x) * e (y * (a - b)) := by
    have h : a * y + b * (x - y) = b * x + y * (a - b) := by
      ring
    simpa only [e, AddChar.map_add_eq_mul] using congrArg e h
  have horth (a b : ZMod N) :
      (∑ y : ZMod N, e (y * (a - b))) =
        if a = b then (N : ℂ) else 0 := by
    simp only [e]
    rw [AddChar.sum_mulShift (a - b) (ZMod.isPrimitive_stdAddChar N)]
    simp [sub_eq_zero, ZMod.card]
  have hexpand (y : ZMod N) :
      (c * (∑ a ∈ J, e (a * y))) * (c * (∑ b ∈ J, e (b * (x - y)))) =
        (c * c) * (∑ a ∈ J, ∑ b ∈ J, e (a * y) * e (b * (x - y))) := by
    calc
      _ = (c * c) * ((∑ a ∈ J, e (a * y)) * (∑ b ∈ J, e (b * (x - y)))) := by
        ring
      _ = _ := by
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum]
  have hdiag (a : ZMod N) (ha : a ∈ J) :
      (∑ b ∈ J, ∑ y : ZMod N, e (b * x) * e (y * (a - b))) =
        e (a * x) * (N : ℂ) := by
    simp_rw [← Finset.mul_sum, horth]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      simp [Ne.symm hba]
    · intro h
      exact (h ha).elim
  calc
    _ = (c * c) * (∑ y : ZMod N, ∑ a ∈ J, ∑ b ∈ J,
          e (b * x) * e (y * (a - b))) := by
      simp only [hexpand, hchar]
      simp only [Finset.mul_sum]
    _ = (c * c) * (∑ a ∈ J, ∑ b ∈ J, ∑ y : ZMod N,
          e (b * x) * e (y * (a - b))) := by
      apply congrArg (fun z : ℂ => (c * c) * z)
      calc
        (∑ y : ZMod N, ∑ a ∈ J, ∑ b ∈ J, e (b * x) * e (y * (a - b))) =
            ∑ a ∈ J, ∑ y : ZMod N, ∑ b ∈ J, e (b * x) * e (y * (a - b)) :=
          Finset.sum_comm
        _ = _ := Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = (c * c) * (∑ a ∈ J, e (a * x) * (N : ℂ)) := by
      apply congrArg (fun z : ℂ => (c * c) * z)
      exact Finset.sum_congr rfl hdiag
    _ = c * (∑ a ∈ J, e (a * x)) := by
      rw [← Finset.sum_mul]
      have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hc : c * (N : ℂ) = 1 := inv_mul_cancel₀ hN
      calc
        _ = (c * (∑ a ∈ J, e (a * x))) * (c * (N : ℂ)) := by ring
        _ = _ := by rw [hc, mul_one]

end SA1
