import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Ring.Commute

/-! Obligation O2: the core identity `P * (1 - b) * P = 0`, in any ring without 2-torsion. -/

namespace Hmps

variable {S : Type*} [Ring S]

/-- `q ≤ p` for idempotents. -/
structure Le (q p : S) : Prop where
  right : q * (1 - p) = 0
  left : (1 - p) * q = 0

/-- The relations of a vertex `[u, v → c]`. -/
structure Link (u v c : S) : Prop where
  comm : u * v = v * u
  pos : Le (u * v) c
  neg : Le (u * (1 - v)) (1 - c)

/-- The two vertices `[u, v → c]` and `[1 - u, v → 1 - c]`. -/
structure Xnor (u v c : S) : Prop where
  pos : Link u v c
  neg : Link (1 - u) v (1 - c)

lemma Le.mul_right {q p : S} (h : Le q p) : q * p = q := by
  have := h.right
  rw [mul_sub, mul_one, sub_eq_zero] at this
  exact this.symm

lemma Le.mul_left {q p : S} (h : Le q p) : p * q = q := by
  have := h.left
  rw [sub_mul, one_mul, sub_eq_zero] at this
  exact this.symm

lemma Le.mul_compl {q p : S} (h : Le q (1 - p)) : q * p = 0 := by
  simpa using h.right

lemma Le.compl_mul {q p : S} (h : Le q (1 - p)) : p * q = 0 := by
  simpa using h.left

lemma Xnor.eq_add {u v c : S} (h : Xnor u v c) : c = u * v + (1 - u) * (1 - v) := by
  have h1 : c * (u * v) = u * v := h.pos.pos.mul_left
  have h2 : c * (u * (1 - v)) = 0 := h.pos.neg.compl_mul
  have h3 : c * ((1 - u) * v) = 0 := h.neg.pos.compl_mul
  have h4 : c * ((1 - u) * (1 - v)) = (1 - u) * (1 - v) := by
    have := h.neg.neg
    rw [sub_sub_cancel] at this
    exact this.mul_left
  calc c = c * (u * v) + c * (u * (1 - v)) + c * ((1 - u) * v)
        + c * ((1 - u) * (1 - v)) := by noncomm_ring
    _ = u * v + (1 - u) * (1 - v) := by rw [h1, h2, h3, h4, add_zero, add_zero]

/-- The involution `2u - 1`. -/
private def sg (u : S) : S := u + u - 1

private lemma sg_mul_self {u : S} (h : u * u = u) : sg u * sg u = 1 := by
  have : sg u * sg u
      = (u * u - u) + (u * u - u) + (u * u - u) + (u * u - u) + 1 := by
    unfold sg; noncomm_ring
  rw [this, h]; simp

private lemma commute_sg {u v : S} (h : Commute u v) : Commute (sg u) (sg v) := by
  have h' : Commute u (sg v) := (h.add_right h).sub_right (Commute.one_right u)
  exact (h'.add_left h').sub_left (Commute.one_left _)

private lemma Xnor.sg_eq {u v c : S} (h : Xnor u v c) :
    sg c = sg u * sg v ∧ Commute (sg u) (sg v) := by
  refine ⟨?_, commute_sg h.pos.comm⟩
  rw [h.eq_add]; unfold sg; noncomm_ring

private lemma mul_cancel_invol {a y : S} (h : a * a = 1) : a * (a * y) = y := by
  rw [← mul_assoc, h, one_mul]

/-- **Core identity.** -/
theorem core (h2 : ∀ a : S, a + a = 0 → a = 0)
    {X1 X2 XX Z1 Z2 ZZ XZ ZX YY b g x P d t : S}
    (hX1 : X1 * X1 = X1) (hX2 : X2 * X2 = X2) (hZ1 : Z1 * Z1 = Z1) (hZ2 : Z2 * Z2 = Z2)
    (hg : g * g = g) (hP : P * P = P)
    (hXX : Xnor X2 X1 XX) (hZZ : Xnor Z2 ZZ Z1) (hYY : Xnor XZ ZX YY)
    (hXZ : Xnor Z2 X1 XZ) (hZX : Xnor X2 ZX Z1) (hsq : Xnor XX ZZ (1 - YY))
    (hbX : b * X1 = X1 * b) (hb : Link (1 - Z1) b g) (hgZ : Le g (1 - Z1))
    (hZg : Z2 * g = g * Z2) (hx : Xnor (1 - g) X2 x)
    (hPX : Le P X1) (hXP : X2 * P = P * X2) (hd : Link Z2 P d) (ht : Link (1 - Z2) P t)
    (htd : Le t (1 - d)) (hxd : x * d = d * x) :
    P * (1 - b) * P = 0 := by
  have a1sq := sg_mul_self hX1
  have a2sq := sg_mul_self hX2
  have c1sq := sg_mul_self hZ1
  have c2sq := sg_mul_self hZ2
  -- signed forms of the square
  obtain ⟨eaa, caa⟩ := hXX.sg_eq
  obtain ⟨ec1, ccc⟩ := hZZ.sg_eq
  obtain ⟨eyy, cyy⟩ := hYY.sg_eq
  obtain ⟨exz, cxz⟩ := hXZ.sg_eq
  obtain ⟨ec1', czx⟩ := hZX.sg_eq
  obtain ⟨esq, -⟩ := hsq.sg_eq
  have hneg : sg (1 - YY) = -sg YY := by unfold sg; noncomm_ring
  rw [hneg] at esq
  have ecc : sg ZZ = sg Z2 * sg Z1 := by rw [ec1, mul_cancel_invol c2sq]
  have ezx : sg ZX = sg X2 * sg Z1 := by rw [ec1', mul_cancel_invol a2sq]
  have c12 : Commute (sg Z1) (sg Z2) := by
    rw [ec1]; exact (Commute.refl (sg Z2)).mul_left ccc.symm
  have hsquare : sg XZ * sg ZX = -(sg XX * sg ZZ) := by
    rw [← eyy, ← esq, neg_neg]
  have hsquare' : sg ZX * sg XZ = -(sg XX * sg ZZ) := by
    rw [← cyy.eq, hsquare]
  -- `Z₂` anticommutes with `X₂`
  have anti22 : sg Z2 * sg X2 = -(sg X2 * sg Z2) := by
    have h := hsquare
    rw [exz, cxz.eq, ezx, eaa, caa.eq, ecc] at h
    have h' : sg X1 * ((sg Z2 * sg X2) * sg Z1)
        = sg X1 * (-(sg X2 * sg Z2) * sg Z1) := by
      simpa only [mul_assoc, neg_mul, mul_neg] using h
    have h'' := congrArg (fun y => sg X1 * y * sg Z1) h'
    simpa only [mul_cancel_invol a1sq, mul_assoc, c1sq, mul_one] using h''
  -- `Z₁` anticommutes with `X₁`
  have anti11 : sg Z1 * sg X1 = -(sg X1 * sg Z1) := by
    have h := hsquare'
    rw [exz, ezx, eaa, ecc, c12.symm.eq] at h
    have h' : sg X2 * (sg Z1 * sg Z2 * sg X1) = sg X2 * -(sg X1 * sg Z1 * sg Z2) := by
      simpa only [mul_assoc, neg_mul, mul_neg] using h
    have h1 := congrArg (fun y => sg X2 * y) h'
    simp only [mul_cancel_invol a2sq] at h1
    have h3 : sg Z2 * (sg Z1 * sg X1) = sg Z2 * -(sg X1 * sg Z1) :=
      calc sg Z2 * (sg Z1 * sg X1) = sg Z1 * sg Z2 * sg X1 := by
            rw [← mul_assoc, c12.symm.eq]
        _ = -(sg X1 * sg Z1 * sg Z2) := h1
        _ = sg Z2 * -(sg X1 * sg Z1) := by
            rw [mul_neg, mul_assoc, c12.eq, ← mul_assoc, ← cxz.eq, mul_assoc]
    have h4 := congrArg (fun y => sg Z2 * y) h3
    simpa only [mul_cancel_invol c2sq] using h4
  -- `g = (1 - Z₁) b`
  have hgw : g = (1 - Z1) * b := by
    have e1 : g * ((1 - Z1) * b) = (1 - Z1) * b := hb.pos.mul_left
    have e2 : g * ((1 - Z1) * (1 - b)) = 0 := hb.neg.compl_mul
    calc g = g * (1 - Z1) := hgZ.mul_right.symm
      _ = g * ((1 - Z1) * b) + g * ((1 - Z1) * (1 - b)) := by noncomm_ring
      _ = (1 - Z1) * b := by rw [e1, e2, add_zero]
  -- `D = 1 - 2g` commutes with `X₂`, `Z₂` and `P`-independent facts
  have hDD : sg (1 - g) * sg (1 - g) = 1 := by
    refine sg_mul_self ?_
    have : (1 - g) * (1 - g) = 1 - g - g + g * g := by noncomm_ring
    rw [this, hg]; abel
  obtain ⟨ex, cDa⟩ := hx.sg_eq
  have cDz : Commute (sg (1 - g)) Z2 := by
    have h : Commute (1 - g) Z2 := (Commute.one_left Z2).sub_left hZg.symm
    exact (h.add_left h).sub_left (Commute.one_left _)
  have cPa : Commute (sg X2) P := by
    have h : Commute X2 P := hXP
    exact (h.add_left h).sub_left (Commute.one_left _)
  -- the relations of `d` and `t`
  have cPz : Commute Z2 P := hd.comm
  have dz : d * Z2 = P * Z2 := by
    have e1 : d * (Z2 * P) = Z2 * P := hd.pos.mul_left
    have e2 : d * (Z2 * (1 - P)) = 0 := hd.neg.compl_mul
    calc d * Z2 = d * (Z2 * P) + d * (Z2 * (1 - P)) := by noncomm_ring
      _ = P * Z2 := by rw [e1, e2, add_zero, cPz.eq]
  have zd : Z2 * d = P * Z2 := by
    have e1 : (Z2 * P) * d = Z2 * P := hd.pos.mul_right
    have e2 : (Z2 * (1 - P)) * d = 0 := hd.neg.mul_compl
    calc Z2 * d = (Z2 * P) * d + (Z2 * (1 - P)) * d := by noncomm_ring
      _ = P * Z2 := by rw [e1, e2, add_zero, cPz.eq]
  have cdz : Commute d (1 - Z2) :=
    (Commute.one_right d).sub_right (show Commute d Z2 from dz.trans zd.symm)
  have cPz' : Commute (1 - Z2) P := ht.comm
  have Pzd : P * (1 - Z2) * d = 0 := by
    have e1 : ((1 - Z2) * P) * t = (1 - Z2) * P := ht.pos.mul_right
    have e2 : t * d = 0 := htd.mul_compl
    rw [← cPz'.eq, ← e1, mul_assoc, e2, mul_zero]
  -- conjugation by `X₂` and by the signed `x`
  have flip : sg X2 * Z2 * sg X2 = 1 - Z2 := by
    have h : sg X2 * sg Z2 * sg X2 = -sg Z2 := by
      rw [mul_assoc, anti22, mul_neg, mul_cancel_invol a2sq]
    have h' : (sg X2 * Z2 * sg X2 - (1 - Z2)) + (sg X2 * Z2 * sg X2 - (1 - Z2))
        = (sg X2 * sg Z2 * sg X2 + sg Z2) + (sg X2 * sg X2 - 1) := by
      unfold sg; noncomm_ring
    rw [h, a2sq, neg_add_cancel, sub_self, add_zero] at h'
    exact sub_eq_zero.mp (h2 _ h')
  have flip' : sg X2 * (1 - Z2) * sg X2 = Z2 := by
    rw [mul_sub, sub_mul, mul_one, a2sq, flip, sub_sub_cancel]
  have cDz' : Commute (sg (1 - g)) (1 - Z2) := (Commute.one_right _).sub_right cDz
  have cXd : Commute (sg x) d := by
    have h : Commute x d := hxd
    exact (h.add_left h).sub_left (Commute.one_left _)
  have XzX : sg x * Z2 * sg x = 1 - Z2 := by
    calc sg x * Z2 * sg x
        = (sg (1 - g) * sg X2) * Z2 * (sg X2 * sg (1 - g)) := by
          conv_lhs => arg 2; rw [ex, cDa.eq]
          rw [ex]
      _ = sg (1 - g) * (sg X2 * Z2 * sg X2) * sg (1 - g) := by simp only [mul_assoc]
      _ = 1 - Z2 := by rw [flip, cDz'.eq, mul_assoc, hDD, mul_one]
  have XX1 : sg x * sg x = 1 := by
    conv_lhs => arg 2; rw [ex, cDa.eq]
    rw [ex, mul_assoc, mul_cancel_invol a2sq, hDD]
  have dz' : d * (1 - Z2) = sg (1 - g) * P * sg (1 - g) * (1 - Z2) := by
    calc d * (1 - Z2) = d * (sg x * Z2 * sg x) := by rw [XzX]
      _ = sg x * (d * Z2) * sg x := by
        simp only [← mul_assoc]; rw [cXd.eq]
      _ = (sg (1 - g) * sg X2) * (P * Z2) * (sg X2 * sg (1 - g)) := by
        rw [dz]
        conv_lhs => arg 2; rw [ex, cDa.eq]
        rw [ex]
      _ = sg (1 - g) * (sg X2 * P) * (Z2 * sg X2) * sg (1 - g) := by
        simp only [mul_assoc]
      _ = sg (1 - g) * P * (sg X2 * Z2 * sg X2) * sg (1 - g) := by
        rw [cPa.eq]; simp only [mul_assoc]
      _ = sg (1 - g) * P * sg (1 - g) * (1 - Z2) := by
        rw [flip, mul_assoc, ← cDz'.eq, ← mul_assoc]
  -- `P D P D = 0`
  have m : P * (sg (1 - g) * P * sg (1 - g)) * (1 - Z2) = 0 := by
    rw [mul_assoc, ← dz', cdz.eq, ← mul_assoc, Pzd]
  have p : P * (sg (1 - g) * P * sg (1 - g)) * Z2 = 0 := by
    have cM : Commute (sg X2) (P * (sg (1 - g) * P * sg (1 - g))) :=
      cPa.mul_right ((cDa.symm.mul_right cPa).mul_right cDa.symm)
    have h := congrArg (fun y => sg X2 * y * sg X2) m
    simp only [mul_zero, zero_mul] at h
    rw [← mul_assoc (sg X2), cM.eq] at h
    rw [← flip']
    simpa only [mul_assoc] using h
  have PDPD : P * (sg (1 - g) * P * sg (1 - g)) = 0 := by
    have h := congrArg₂ (· + ·) p m
    simpa only [← mul_add, add_sub_cancel, mul_one, add_zero] using h
  have PDP : P * sg (1 - g) * P = 0 := by
    have h := congrArg (fun y => y * sg (1 - g)) PDPD
    simpa only [zero_mul, mul_assoc, hDD, mul_one] using h
  -- the readout
  have XcX : X1 * sg Z1 * X1 = 0 := by
    have h : (X1 * sg Z1 + sg Z1 * X1 - sg Z1) + (X1 * sg Z1 + sg Z1 * X1 - sg Z1)
        = sg Z1 * sg X1 + sg X1 * sg Z1 := by
      unfold sg; noncomm_ring
    rw [anti11, neg_add_cancel] at h
    have h' := congrArg (fun y => X1 * y) (sub_eq_zero.mp (h2 _ h))
    simp only [mul_add, ← mul_assoc, hX1] at h'
    exact add_left_cancel (h'.trans (add_zero _).symm)
  have XwX : X1 * (1 - Z1) * X1 + X1 * (1 - Z1) * X1 = X1 := by
    have h : X1 * (1 - Z1) * X1 + X1 * (1 - Z1) * X1
        = X1 * X1 - X1 * sg Z1 * X1 := by
      unfold sg; noncomm_ring
    rw [h, XcX, hX1, sub_zero]
  have XgX : X1 * g * X1 + X1 * g * X1 = X1 * b * X1 := by
    have cbw : (1 - Z1) * b = b * (1 - Z1) := hb.comm
    have e : X1 * g * X1 = b * (X1 * (1 - Z1) * X1) := by
      rw [hgw, cbw]
      simp only [← mul_assoc]
      rw [hbX]
    rw [e, ← mul_add, XwX, ← hbX, mul_assoc, hX1]
  have PgP : P * g * P + P * g * P = P * b * P := by
    have e : ∀ y : S, P * y * P = P * (X1 * y * X1) * P := by
      intro y
      simp only [← mul_assoc]
      rw [hPX.mul_right, mul_assoc (P * y), hPX.mul_left]
    rw [e g, e b, ← add_mul, ← mul_add, XgX]
  have expand : P * sg (1 - g) * P = P * P - (P * g * P + P * g * P) := by
    unfold sg; noncomm_ring
  rw [PDP, PgP, hP] at expand
  rw [mul_sub, mul_one, sub_mul, hP]
  exact expand.symm

end Hmps
