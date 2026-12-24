import Hmps.Colouring
import Hmps.Core
import Hmps.Graph
import Mathlib.RingTheory.Idempotents

/-! The readout `w * w' = 0` for the graph colouring relations in rings without 2-torsion. -/

namespace Hmps

namespace Readout

/-- The vertices `n, n+1, n+2`. -/
def sv (n : Fin 99) : Fin 3 → Fin 99 := ![n, n + 1, n + 2]

/-- The prism over the triangle `0, 1, 2` whose other triangle starts at `n`. -/
theorem prism (n : Fin 99)
    (h : graph.Adj n (n + 1) ∧ graph.Adj n (n + 2) ∧ graph.Adj (n + 1) (n + 2) ∧
      graph.Adj 0 n ∧ graph.Adj 1 (n + 1) ∧ graph.Adj 2 (n + 2)) :
    Prism graph (sv 0) (sv n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, ⟨h1, h2, h3⟩, h4, h5, h6⟩ <;> decide +kernel

variable {A : Type*} [Ring A] {p : Fin 99 → Fin 3 → A}

/-- The idempotent of the corner: the triangle `0, 1, 2` coloured `0, 1, 2`. -/
def E (p : Fin 99 → Fin 3 → A) : A := p 0 0 * p 1 1 * p 2 2

section
variable (hp : IsQuantumColouring graph p)
include hp

theorem tri : Triangle graph (sv 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem comm01 : Commute (p 0 0) (p 1 1) := hp.triangle_commute (tri hp) 0 1 0 1
theorem comm02 : Commute (p 0 0) (p 2 2) := hp.triangle_commute (tri hp) 0 2 0 2
theorem comm12 : Commute (p 1 1) (p 2 2) := hp.triangle_commute (tri hp) 1 2 1 2

theorem E_eq0 : p 0 0 * E p = E p := by
  unfold E; rw [← mul_assoc, ← mul_assoc, hp.idem]

theorem E_eq1 : p 1 1 * E p = E p := by
  unfold E
  rw [← mul_assoc, ← mul_assoc, ← (comm01 hp).eq, mul_assoc (p 0 0), hp.idem]

theorem E_eq2 : p 2 2 * E p = E p := by
  unfold E
  rw [← mul_assoc, ← mul_assoc, ← (comm02 hp).eq, mul_assoc (p 0 0), ← (comm12 hp).eq,
    mul_assoc, mul_assoc, hp.idem]
  simp only [mul_assoc]

theorem E_idem : E p * E p = E p := by
  have h : E p * E p = p 0 0 * (p 1 1 * (p 2 2 * E p)) := by simp only [E, mul_assoc]
  rw [h, E_eq2 hp, E_eq1 hp, E_eq0 hp]

theorem E_comm {n : Fin 99} (h : Prism graph (sv 0) (sv n)) (k c : Fin 3) :
    Commute (p (sv n k) c) (E p) :=
  ((hp.prism_commute h k 0 c 0).mul_right (hp.prism_commute h k 1 c 1)).mul_right
    (hp.prism_commute h k 2 c 2)

/-- The idempotent carried by the prism at `n`. -/
theorem prism_values {n : Fin 99} (h : Prism graph (sv 0) (sv n)) :
    (p n 0 * E p = 0 ∧ p n 2 * E p = E p - p n 1 * E p) ∧
    (p (n + 1) 0 * E p = E p - p n 1 * E p ∧ p (n + 1) 1 * E p = 0 ∧
      p (n + 1) 2 * E p = p n 1 * E p) ∧
    (p (n + 2) 0 * E p = p n 1 * E p ∧ p (n + 2) 1 * E p = E p - p n 1 * E p ∧
      p (n + 2) 2 * E p = 0) := by
  have diag : ∀ i : Fin 3, ∀ x : Fin 99, ∀ c, graph.Adj (sv n i) x → p x c * E p = E p →
      p (sv n i) c * E p = 0 := by
    intro i x c hadj hx
    rw [← hx, ← mul_assoc, hp.edge _ _ c hadj, zero_mul]
  have d0 : p n 0 * E p = 0 := diag 0 0 0 (h.e0.symm) (E_eq0 hp)
  have d1 : p (n + 1) 1 * E p = 0 := diag 1 1 1 (h.e1.symm) (E_eq1 hp)
  have d2 : p (n + 2) 2 * E p = 0 := diag 2 2 2 (h.e2.symm) (E_eq2 hp)
  have col : ∀ c, p n c * E p + p (n + 1) c * E p + p (n + 2) c * E p = E p := by
    intro c
    have := hp.triangle_row h.S c
    change p n c + p (n + 1) c + p (n + 2) c = 1 at this
    rw [← add_mul, ← add_mul, this, one_mul]
  have row : ∀ v, p v 0 * E p + p v 1 * E p + p v 2 * E p = E p := by
    intro v; rw [← add_mul, ← add_mul, hp.sum012, one_mul]
  have c0 := col 0
  have c1 := col 1
  have c2 := col 2
  have r0 := row n
  have r1 := row (n + 1)
  have r2 := row (n + 2)
  rw [d0, zero_add] at c0 r0
  rw [d1, add_zero] at c1 r1
  rw [d2, add_zero] at c2 r2
  have a02 : p n 2 * E p = E p - p n 1 * E p := eq_sub_of_add_eq' r0
  have a21 : p (n + 2) 1 * E p = E p - p n 1 * E p := eq_sub_of_add_eq' c1
  have a12 : p (n + 1) 2 * E p = p n 1 * E p := by
    rw [a02] at c2
    have := eq_sub_of_add_eq' c2
    rwa [sub_sub_cancel] at this
  have a10 : p (n + 1) 0 * E p = E p - p n 1 * E p := by
    rw [a12] at r1; exact eq_sub_of_add_eq r1
  have a20 : p (n + 2) 0 * E p = p n 1 * E p := by
    rw [a10] at c0
    have := eq_sub_of_add_eq' c0
    rwa [sub_sub_cancel] at this
  exact ⟨⟨d0, a02⟩, ⟨a10, d1, a12⟩, ⟨a20, a21, d2⟩⟩

end

/-! ### The corner -/

section
variable (hp : IsQuantumColouring graph p)
include hp

theorem idemE : IsIdempotentElem (E p) := E_idem hp

/-- The corner ring `E A E`. -/
abbrev S := (idemE hp).Corner

theorem mem_S (x : A) (hx : Commute x (E p)) : x * E p ∈ Subsemigroup.corner (E p) := by
  rw [Subsemigroup.mem_corner_iff (idemE hp)]
  refine ⟨?_, ?_⟩
  · rw [← mul_assoc, ← hx.eq, mul_assoc, (idemE hp).eq]
  · rw [mul_assoc, (idemE hp).eq]

/-- The value of the prism at `n` as an element of the corner. -/
def V (n : Fin 99) (h : Prism graph (sv 0) (sv n)) : S hp :=
  ⟨p n 1 * E p, mem_S hp _ (E_comm hp h 0 1)⟩

theorem val_V (n h) : (V hp n h).1 = p n 1 * E p := rfl
theorem val_mul (a b : S hp) : (a * b).1 = a.1 * b.1 := rfl
theorem val_add (a b : S hp) : (a + b).1 = a.1 + b.1 := rfl
theorem val_sub (a b : S hp) : (a - b).1 = a.1 - b.1 := rfl
theorem val_one : (1 : S hp).1 = E p := rfl
theorem val_zero : (0 : S hp).1 = 0 := rfl

theorem V_idem (n h) : V hp n h * V hp n h = V hp n h := by
  apply Subtype.ext
  change (p n 1 * E p) * (p n 1 * E p) = p n 1 * E p
  have c : Commute (p n 1) (E p) := E_comm hp h 0 1
  rw [mul_assoc, ← mul_assoc (E p), ← c.eq, mul_assoc, (idemE hp).eq, ← mul_assoc, hp.idem]

theorem le_mk (q r : S hp) (h1 : q.1 * (E p - r.1) = 0) (h2 : (E p - r.1) * q.1 = 0) : Le q r :=
  ⟨Subtype.ext h1, Subtype.ext h2⟩

/-- Edge between the first vertices of two prisms: complementary values. -/
theorem V_compl {n m : Fin 99} (hn hm) (hadj : graph.Adj n m) : V hp m hm = 1 - V hp n hn := by
  apply Subtype.ext
  change p m 1 * E p = E p - p n 1 * E p
  obtain ⟨⟨-, n2⟩, -⟩ := prism_values hp hn
  obtain ⟨⟨-, m2⟩, -⟩ := prism_values hp hm
  have cn : Commute (p n 1) (E p) := E_comm hp hn 0 1
  have cm : Commute (p m 1) (E p) := E_comm hp hm 0 1
  have h1 : (p n 1 * E p) * (p m 1 * E p) = 0 := by
    rw [mul_assoc, ← mul_assoc (E p), ← cm.eq, mul_assoc, (idemE hp).eq, ← mul_assoc,
      hp.edge n m 1 hadj, zero_mul]
  have h2 : (p n 2 * E p) * (p m 2 * E p) = 0 := by
    have cm2 : Commute (p m 2) (E p) := E_comm hp hm 0 2
    rw [mul_assoc, ← mul_assoc (E p), ← cm2.eq, mul_assoc, (idemE hp).eq, ← mul_assoc,
      hp.edge n m 2 hadj, zero_mul]
  have uE : (p n 1 * E p) * E p = p n 1 * E p := by rw [mul_assoc, (idemE hp).eq]
  have em' : E p * (p m 1 * E p) = p m 1 * E p := by
    rw [← mul_assoc, ← cm.eq, mul_assoc, (idemE hp).eq]
  rw [n2, m2, sub_mul, mul_sub, mul_sub, (idemE hp).eq, em', uE, h1, sub_zero] at h2
  rw [eq_comm, ← sub_eq_zero]
  rw [← h2]; abel

/-- Edge `s₀(P) ~ s₁(Q)`: `q ≤ p`. -/
theorem V_le {P Q : Fin 99} (hP hQ) (hadj : graph.Adj P (Q + 1)) : Le (V hp Q hQ) (V hp P hP) := by
  obtain ⟨⟨-, P2⟩, -⟩ := prism_values hp hP
  obtain ⟨-, ⟨-, -, Q2⟩, -⟩ := prism_values hp hQ
  have cP : Commute (p P 2) (E p) := E_comm hp hP 0 2
  have cQ : Commute (p (Q + 1) 2) (E p) := E_comm hp hQ 1 2
  refine le_mk hp _ _ ?_ ?_
  · change (p Q 1 * E p) * (E p - p P 1 * E p) = 0
    rw [← P2, ← Q2, mul_assoc, ← mul_assoc (E p), ← cP.eq, mul_assoc, (idemE hp).eq, ← mul_assoc,
      hp.edge _ _ 2 hadj.symm, zero_mul]
  · change (E p - p P 1 * E p) * (p Q 1 * E p) = 0
    rw [← P2, ← Q2, mul_assoc, ← mul_assoc (E p), ← cQ.eq, mul_assoc, (idemE hp).eq, ← mul_assoc,
      hp.edge _ _ 2 hadj, zero_mul]

/-- The vertex `y = [u, v]`, adjacent to `s₂(ū)`, `s₀(u)`, `s₁(v)`. -/
theorem cheap {U U' W : Fin 99} (hU : Prism graph (sv 0) (sv U))
    (hU' : Prism graph (sv 0) (sv U')) (hW : Prism graph (sv 0) (sv W))
    (hc : V hp U' hU' = 1 - V hp U hU) (y : Fin 99)
    (a1 : graph.Adj y (U' + 2)) (a2 : graph.Adj y U) (a3 : graph.Adj y (W + 1)) :
    let u := p U 1 * E p
    let v := p W 1 * E p
    u * v = p y 0 * E p ∧ v * u = E p * p y 0 ∧ u = p y 0 * E p + p y 2 * E p ∧
      u = E p * p y 0 + E p * p y 2 ∧ p y 2 * E p = u - u * v ∧ E p * p y 2 = u - v * u ∧
      p y 2 * v = 0 ∧ v * p y 2 = 0 := by
  intro u v
  have ee := (idemE hp).eq
  have hu' : p U' 1 * E p = E p - u := by
    have := congrArg Subtype.val hc
    exact this
  obtain ⟨-, -, ⟨s20, s21, -⟩⟩ := prism_values hp hU'
  obtain ⟨⟨-, s02⟩, -⟩ := prism_values hp hU
  obtain ⟨-, ⟨s10, -, s12⟩, -⟩ := prism_values hp hW
  rw [hu'] at s20
  rw [hu', sub_sub_cancel] at s21
  have cu : Commute (p U 1) (E p) := E_comm hp hU 0 1
  have cv : Commute (p W 1) (E p) := E_comm hp hW 0 1
  have Eu : E p * u = u := by simp only [u]; rw [← mul_assoc, ← cu.eq, mul_assoc, ee]
  have uE : u * E p = u := by simp only [u]; rw [mul_assoc, ee]
  have Ev : E p * v = v := by simp only [v]; rw [← mul_assoc, ← cv.eq, mul_assoc, ee]
  have vE : v * E p = v := by simp only [v]; rw [mul_assoc, ee]
  -- a `y` entry kills every corner value of an adjacent entry, on both sides
  have kill : ∀ (x : Fin 99) (c : Fin 3), graph.Adj y x → Commute (p x c) (E p) →
      p y c * (p x c * E p) = 0 ∧ (p x c * E p) * p y c = 0 := by
    intro x c hadj hx
    refine ⟨?_, ?_⟩
    · rw [← mul_assoc, hp.edge _ _ c hadj, zero_mul]
    · rw [hx.eq, mul_assoc, hp.edge _ _ c hadj.symm, mul_zero]
  have k0 := kill (U' + 2) 0 a1 (E_comm hp hU' 2 0)
  rw [s20] at k0
  have k1 := kill (U' + 2) 1 a1 (E_comm hp hU' 2 1)
  rw [s21] at k1
  have k2 := kill U 2 a2 (E_comm hp hU 0 2)
  rw [s02] at k2
  have k3 := kill (W + 1) 0 a3 (E_comm hp hW 1 0)
  rw [s10] at k3
  have k4 := kill (W + 1) 2 a3 (E_comm hp hW 1 2)
  rw [s12] at k4
  have y0u : p y 0 * u = p y 0 * E p := by
    have := k0.1; rw [mul_sub, sub_eq_zero] at this; exact this.symm
  have uy0 : u * p y 0 = E p * p y 0 := by
    have := k0.2; rw [sub_mul, sub_eq_zero] at this; exact this.symm
  have y2u : p y 2 * u = p y 2 * E p := by
    have := k2.1; rw [mul_sub, sub_eq_zero] at this; exact this.symm
  have uy2 : u * p y 2 = E p * p y 2 := by
    have := k2.2; rw [sub_mul, sub_eq_zero] at this; exact this.symm
  have y0v : p y 0 * v = p y 0 * E p := by
    have := k3.1; rw [mul_sub, sub_eq_zero] at this; exact this.symm
  have vy0 : v * p y 0 = E p * p y 0 := by
    have := k3.2; rw [sub_mul, sub_eq_zero] at this; exact this.symm
  have ysum : p y 0 + p y 1 + p y 2 = 1 := hp.sum012 y
  have y2v : p y 2 * v = 0 := k4.1
  have vy2 : v * p y 2 = 0 := k4.2
  have uvsplit : u * v = p y 0 * (u * v) + p y 2 * (u * v) := by
    conv_lhs => rw [← one_mul (u * v), ← ysum]
    rw [add_mul, add_mul, ← mul_assoc (p y 1), k1.1, zero_mul, add_zero]
  have huv : u * v = p y 0 * E p := by
    rw [uvsplit, ← mul_assoc, y0u, mul_assoc, Ev, y0v, ← mul_assoc (p y 2), y2u, mul_assoc,
      Ev, y2v, add_zero]
  have vusplit : v * u = v * u * p y 0 + v * u * p y 2 := by
    conv_lhs => rw [← mul_one (v * u), ← ysum]
    rw [mul_add, mul_add, mul_assoc v u (p y 1), k1.2, mul_zero, add_zero]
  have hvu : v * u = E p * p y 0 := by
    rw [vusplit, mul_assoc, uy0, ← mul_assoc v, vE, vy0, mul_assoc v u (p y 2), uy2,
      ← mul_assoc v, vE, vy2, add_zero]
  have usum : u = p y 0 * E p + p y 2 * E p := by
    have : u = p y 0 * u + p y 1 * u + p y 2 * u := by
      rw [← add_mul, ← add_mul, ysum, one_mul]
    rwa [k1.1, add_zero, y0u, y2u] at this
  have usum' : u = E p * p y 0 + E p * p y 2 := by
    have : u = u * p y 0 + u * p y 1 + u * p y 2 := by
      rw [← mul_add, ← mul_add, ysum, mul_one]
    rwa [k1.2, add_zero, uy0, uy2] at this
  refine ⟨huv, hvu, usum, usum', ?_, ?_, y2v, vy2⟩
  · rw [huv]; exact eq_sub_of_add_eq' usum.symm
  · rw [hvu]; exact eq_sub_of_add_eq' usum'.symm

theorem uv_comm {U U' W : Fin 99} (hU : Prism graph (sv 0) (sv U))
    (hU' : Prism graph (sv 0) (sv U')) (hW : Prism graph (sv 0) (sv W))
    (hc : V hp U' hU' = 1 - V hp U hU) (y : Fin 99)
    (a1 : graph.Adj y (U' + 2)) (a2 : graph.Adj y U) (a3 : graph.Adj y (W + 1)) :
    V hp U hU * V hp W hW = V hp W hW * V hp U hU := by
  obtain ⟨huv, hvu, -⟩ := cheap hp hU hU' hW hc y a1 a2 a3
  apply Subtype.ext
  change (p U 1 * E p) * (p W 1 * E p) = (p W 1 * E p) * (p U 1 * E p)
  have ee := (idemE hp).eq
  have cu : Commute (p U 1) (E p) := E_comm hp hU 0 1
  have cv : Commute (p W 1) (E p) := E_comm hp hW 0 1
  have h1 : E p * ((p U 1 * E p) * (p W 1 * E p)) = (p U 1 * E p) * (p W 1 * E p) := by
    rw [← mul_assoc, ← mul_assoc (E p) (p U 1), ← cu.eq, mul_assoc (p U 1) (E p), ee]
  have h2 : ((p W 1 * E p) * (p U 1 * E p)) * E p = (p W 1 * E p) * (p U 1 * E p) := by
    rw [mul_assoc, mul_assoc (p U 1), ee]
  calc (p U 1 * E p) * (p W 1 * E p)
      = E p * (p y 0 * E p) := by rw [← huv, h1]
    _ = (E p * p y 0) * E p := by rw [mul_assoc]
    _ = (p W 1 * E p) * (p U 1 * E p) := by rw [← hvu, h2]

theorem link {U U' W C : Fin 99} (hU : Prism graph (sv 0) (sv U))
    (hU' : Prism graph (sv 0) (sv U')) (hW : Prism graph (sv 0) (sv W))
    (hC : Prism graph (sv 0) (sv C))
    (hc : V hp U' hU' = 1 - V hp U hU) (y : Fin 99)
    (a1 : graph.Adj y (U' + 2)) (a2 : graph.Adj y U) (a3 : graph.Adj y (W + 1))
    (a4 : graph.Adj y (C + 1)) : Link (V hp U hU) (V hp W hW) (V hp C hC) := by
  have hcomm := uv_comm hp hU hU' hW hc y a1 a2 a3
  obtain ⟨huv, hvu, -, -, y2u, uy2, -, -⟩ := cheap hp hU hU' hW hc y a1 a2 a3
  have ee := (idemE hp).eq
  obtain ⟨-, ⟨c10, -, c12⟩, -⟩ := prism_values hp hC
  have k0 : p y 0 * (E p - p C 1 * E p) = 0 ∧ (E p - p C 1 * E p) * p y 0 = 0 := by
    have cc : Commute (p (C + 1) 0) (E p) := E_comm hp hC 1 0
    rw [← c10]
    refine ⟨?_, ?_⟩
    · rw [← mul_assoc, hp.edge _ _ 0 a4, zero_mul]
    · rw [cc.eq, mul_assoc, hp.edge _ _ 0 a4.symm, mul_zero]
  have k2 : p y 2 * (p C 1 * E p) = 0 ∧ (p C 1 * E p) * p y 2 = 0 := by
    have cc : Commute (p (C + 1) 2) (E p) := E_comm hp hC 1 2
    rw [← c12]
    refine ⟨?_, ?_⟩
    · rw [← mul_assoc, hp.edge _ _ 2 a4, zero_mul]
    · rw [cc.eq, mul_assoc, hp.edge _ _ 2 a4.symm, mul_zero]
  have cC : Commute (p C 1) (E p) := E_comm hp hC 0 1
  have Ec : E p * (p C 1 * E p) = p C 1 * E p := by rw [← mul_assoc, ← cC.eq, mul_assoc, ee]
  have cE : (p C 1 * E p) * E p = p C 1 * E p := by rw [mul_assoc, ee]
  have E1 : E p * (E p - p C 1 * E p) = E p - p C 1 * E p := by rw [mul_sub, ee, Ec]
  have E2 : (E p - p C 1 * E p) * E p = E p - p C 1 * E p := by rw [sub_mul, ee, cE]
  have hvu' : (p U 1 * E p) * (p W 1 * E p) = E p * p y 0 := by
    have := congrArg Subtype.val hcomm
    exact this.trans hvu
  refine ⟨hcomm, le_mk hp _ _ ?_ ?_, le_mk hp _ _ ?_ ?_⟩
  · change (p U 1 * E p) * (p W 1 * E p) * (E p - p C 1 * E p) = 0
    rw [huv, mul_assoc, E1, k0.1]
  · change (E p - p C 1 * E p) * ((p U 1 * E p) * (p W 1 * E p)) = 0
    rw [hvu', ← mul_assoc, E2, k0.2]
  · change (p U 1 * E p) * (E p - p W 1 * E p) * (E p - (E p - p C 1 * E p)) = 0
    have uE : (p U 1 * E p) * E p = p U 1 * E p := by rw [mul_assoc, ee]
    rw [sub_sub_cancel, mul_sub, uE, ← y2u, mul_assoc, Ec, k2.1]
  · change (E p - (E p - p C 1 * E p)) * ((p U 1 * E p) * (E p - p W 1 * E p)) = 0
    have uE : (p U 1 * E p) * E p = p U 1 * E p := by rw [mul_assoc, ee]
    have h : (p U 1 * E p) * (E p - p W 1 * E p) = E p * p y 2 := by
      rw [mul_sub, uE, uy2]
      congr 1
      exact congrArg Subtype.val hcomm
    rw [sub_sub_cancel, h, ← mul_assoc, cE, k2.2]

theorem xnor {U U' W C C' : Fin 99} (hU : Prism graph (sv 0) (sv U))
    (hU' : Prism graph (sv 0) (sv U')) (hW : Prism graph (sv 0) (sv W))
    (hC : Prism graph (sv 0) (sv C)) (hC' : Prism graph (sv 0) (sv C'))
    (hu : graph.Adj U U') (hcc : graph.Adj C C') (y y' : Fin 99)
    (a : graph.Adj y (U' + 2) ∧ graph.Adj y U ∧ graph.Adj y (W + 1) ∧ graph.Adj y (C + 1))
    (b : graph.Adj y' (U + 2) ∧ graph.Adj y' U' ∧ graph.Adj y' (W + 1) ∧ graph.Adj y' (C' + 1)) :
    Xnor (V hp U hU) (V hp W hW) (V hp C hC) := by
  have h1 := V_compl hp hU hU' hu
  have h2 := V_compl hp hC hC' hcc
  have h3 : V hp U hU = 1 - V hp U' hU' := by rw [h1, sub_sub_cancel]
  refine ⟨link hp hU hU' hW hC h1 y a.1 a.2.1 a.2.2.1 a.2.2.2, ?_⟩
  rw [← h1, ← h2]
  exact link hp hU' hU hW hC' h3 y' b.1 b.2.1 b.2.2.1 b.2.2.2

end

end Readout

open Readout in
/-- **O3, the readout.** -/
theorem readout {A : Type*} [Ring A] (h2 : ∀ a : A, a + a = 0 → a = 0) {p : Fin 99 → Fin 3 → A}
    (hp : IsQuantumColouring graph p) :
    (p 1 1 * p 83 1 * p 64 2) * (p 64 2 * p 83 1 * p 1 1) = 0 := by
  have P4 := prism 4 (by decide +kernel)
  have P7 := prism 7 (by decide +kernel)
  have P10 := prism 10 (by decide +kernel)
  have P13 := prism 13 (by decide +kernel)
  have P17 := prism 17 (by decide +kernel)
  have P21 := prism 21 (by decide +kernel)
  have P24 := prism 24 (by decide +kernel)
  have P27 := prism 27 (by decide +kernel)
  have P30 := prism 30 (by decide +kernel)
  have P34 := prism 34 (by decide +kernel)
  have P38 := prism 38 (by decide +kernel)
  have P41 := prism 41 (by decide +kernel)
  have P44 := prism 44 (by decide +kernel)
  have P47 := prism 47 (by decide +kernel)
  have P51 := prism 51 (by decide +kernel)
  have P61 := prism 61 (by decide +kernel)
  have P64 := prism 64 (by decide +kernel)
  have P68 := prism 68 (by decide +kernel)
  have P73 := prism 73 (by decide +kernel)
  have P76 := prism 76 (by decide +kernel)
  have P80 := prism 80 (by decide +kernel)
  have P83 := prism 83 (by decide +kernel)
  have P88 := prism 88 (by decide +kernel)
  have P92 := prism 92 (by decide +kernel)
  have P95 := prism 95 (by decide +kernel)
  have h2S : ∀ a : S hp, a + a = 0 → a = 0 := fun a ha =>
    Subtype.ext (h2 _ (congrArg Subtype.val ha))
  have XX : Xnor (V hp 7 P7) (V hp 10 P10) (V hp 13 P13) :=
    xnor hp P7 P4 P10 P13 P17 (by decide +kernel) (by decide +kernel) 3 16
      (by decide +kernel) (by decide +kernel)
  have ZZ : Xnor (V hp 24 P24) (V hp 27 P27) (V hp 30 P30) :=
    xnor hp P24 P21 P27 P30 P34 (by decide +kernel) (by decide +kernel) 20 33
      (by decide +kernel) (by decide +kernel)
  have YY : Xnor (V hp 41 P41) (V hp 44 P44) (V hp 47 P47) :=
    xnor hp P41 P38 P44 P47 P51 (by decide +kernel) (by decide +kernel) 37 50
      (by decide +kernel) (by decide +kernel)
  have XZ : Xnor (V hp 24 P24) (V hp 10 P10) (V hp 41 P41) :=
    xnor hp P24 P21 P10 P41 P38 (by decide +kernel) (by decide +kernel) 54 55
      (by decide +kernel) (by decide +kernel)
  have ZX : Xnor (V hp 7 P7) (V hp 44 P44) (V hp 30 P30) :=
    xnor hp P7 P4 P44 P30 P34 (by decide +kernel) (by decide +kernel) 56 57
      (by decide +kernel) (by decide +kernel)
  have sq : Xnor (V hp 13 P13) (V hp 27 P27) (1 - V hp 47 P47) := by
    rw [← V_compl hp P47 P51 (by decide +kernel)]
    exact xnor hp P13 P17 P27 P51 P47 (by decide +kernel) (by decide +kernel) 58 59
      (by decide +kernel) (by decide +kernel)
  have hbX : V hp 64 P64 * V hp 10 P10 = V hp 10 P10 * V hp 64 P64 :=
    uv_comm hp P64 P61 P10 (V_compl hp P64 P61 (by decide +kernel)) 60
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hb : Link (1 - V hp 30 P30) (V hp 64 P64) (V hp 68 P68) := by
    rw [← V_compl hp P30 P34 (by decide +kernel)]
    exact link hp P34 P30 P64 P68 (V_compl hp P34 P30 (by decide +kernel)) 67
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hgZ : Le (V hp 68 P68) (1 - V hp 30 P30) := by
    rw [← V_compl hp P30 P34 (by decide +kernel)]
    exact V_le hp P34 P68 (by decide +kernel)
  have hZg : V hp 24 P24 * V hp 68 P68 = V hp 68 P68 * V hp 24 P24 :=
    uv_comm hp P24 P21 P68 (V_compl hp P24 P21 (by decide +kernel)) 71
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hx : Xnor (1 - V hp 68 P68) (V hp 7 P7) (V hp 76 P76) := by
    rw [← V_compl hp P68 P73 (by decide +kernel)]
    exact xnor hp P73 P68 P7 P76 P80 (by decide +kernel) (by decide +kernel) 72 79
      (by decide +kernel) (by decide +kernel)
  have hPX : Le (V hp 83 P83) (V hp 10 P10) := V_le hp P10 P83 (by decide +kernel)
  have hXP : V hp 7 P7 * V hp 83 P83 = V hp 83 P83 * V hp 7 P7 :=
    uv_comm hp P7 P4 P83 (V_compl hp P7 P4 (by decide +kernel)) 86
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hd : Link (V hp 24 P24) (V hp 83 P83) (V hp 88 P88) :=
    link hp P24 P21 P83 P88 (V_compl hp P24 P21 (by decide +kernel)) 87
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ht : Link (1 - V hp 24 P24) (V hp 83 P83) (V hp 92 P92) := by
    rw [← V_compl hp P24 P21 (by decide +kernel)]
    exact link hp P21 P24 P83 P92 (V_compl hp P21 P24 (by decide +kernel)) 91
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have htd : Le (V hp 92 P92) (1 - V hp 88 P88) := by
    rw [← V_compl hp P88 P95 (by decide +kernel)]
    exact V_le hp P95 P92 (by decide +kernel)
  have hxd : V hp 76 P76 * V hp 88 P88 = V hp 88 P88 * V hp 76 P76 :=
    uv_comm hp P76 P80 P88 (V_compl hp P76 P80 (by decide +kernel)) 98
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hcore := core h2S (V_idem hp 10 P10) (V_idem hp 7 P7) (V_idem hp 30 P30)
    (V_idem hp 24 P24) (V_idem hp 68 P68) (V_idem hp 83 P83) XX ZZ YY XZ ZX sq hbX hb hgZ hZg
    hx hPX hXP hd ht htd hxd
  -- back to `A`
  have ee := (idemE hp).eq
  have hc : (p 83 1 * E p) * (E p - p 64 1 * E p) * (p 83 1 * E p) = 0 :=
    congrArg Subtype.val hcore
  obtain ⟨⟨-, b2⟩, -⟩ := prism_values hp P64
  rw [← b2] at hc
  have cP : Commute (p 83 1) (E p) := E_comm hp P83 0 1
  have cb : Commute (p 64 2) (E p) := E_comm hp P64 0 2
  have tP : ∀ j c, Commute (p 83 1) (p (sv 0 j) c) := fun j c => hp.prism_commute P83 0 j 1 c
  have P02 : Commute (p 83 1) (p 0 2) := tP 0 2
  have h064 : p 0 2 * p 64 2 = 0 := hp.edge 0 64 2 (by decide +kernel)
  have h640 : p 64 2 * p 0 2 = 0 := hp.edge 64 0 2 (by decide +kernel)
  have h101 : p 1 1 * p 0 1 = 0 := hp.edge 1 0 1 (by decide +kernel)
  have h011 : p 0 1 * p 1 1 = 0 := hp.edge 0 1 1 (by decide +kernel)
  have h200 : p 2 0 * p 0 0 = 0 := hp.edge 2 0 0 (by decide +kernel)
  have h211 : p 2 1 * p 1 1 = 0 := hp.edge 2 1 1 (by decide +kernel)
  have hE : p 0 0 * p 1 1 = E p := by
    have a : p 0 0 * p 1 1 = p 0 0 * p 1 1 * (p 2 0 + p 2 1 + p 2 2) := by
      rw [hp.sum012, mul_one]
    have z0 : p 0 0 * p 1 1 * p 2 0 = 0 := by
      have c : Commute (p 0 0) (p 1 1) := comm01 hp
      rw [c.eq, mul_assoc, hp.edge 0 2 0 (by decide +kernel), mul_zero]
    have z1 : p 0 0 * p 1 1 * p 2 1 = 0 := by
      rw [mul_assoc, hp.edge 1 2 1 (by decide +kernel), mul_zero]
    rw [mul_add, mul_add, z0, z1, zero_add, zero_add] at a
    exact a
  have h10 : p 1 1 * p 0 0 = E p := by rw [← (comm01 hp).eq, hE]
  have s1 : p 1 1 = p 1 1 * p 0 0 + p 1 1 * p 0 2 := by
    conv_lhs => rw [← mul_one (p 1 1), ← hp.sum012 0]
    rw [mul_add, mul_add, h101, add_zero]
  have s2 : p 1 1 = p 0 0 * p 1 1 + p 0 2 * p 1 1 := by
    conv_lhs => rw [← one_mul (p 1 1), ← hp.sum012 0]
    rw [add_mul, add_mul, h011, add_zero]
  have hm : ∀ a b : A, Commute b (E p) → (a * E p) * (b * E p) = a * b * E p := by
    intro a b c
    rw [mul_assoc, ← mul_assoc (E p), ← c.eq, mul_assoc b, ee, ← mul_assoc]
  have w1 : p 1 1 * p 83 1 * p 64 2 = (p 83 1 * E p) * (p 64 2 * E p) := by
    have z : p 1 1 * p 0 2 * p 83 1 * p 64 2 = 0 := by
      rw [mul_assoc (p 1 1), ← P02.eq, mul_assoc, mul_assoc, h064, mul_zero, mul_zero]
    have e : p 1 1 * p 83 1 * p 64 2 = E p * p 83 1 * p 64 2 := by
      conv_lhs => rw [s1]
      rw [add_mul, add_mul, z, add_zero, h10]
    rw [e, hm _ _ cb, ← cP.eq, mul_assoc, ← cb.eq, ← mul_assoc]
  have w2 : p 64 2 * p 83 1 * p 1 1 = (p 64 2 * E p) * (p 83 1 * E p) := by
    have z : p 64 2 * p 83 1 * (p 0 2 * p 1 1) = 0 := by
      rw [mul_assoc, ← mul_assoc (p 83 1), P02.eq, mul_assoc (p 0 2), ← mul_assoc (p 64 2),
        h640, zero_mul]
    have e : p 64 2 * p 83 1 * p 1 1 = p 64 2 * p 83 1 * E p := by
      conv_lhs => rw [s2]
      rw [mul_add, z, add_zero, hE]
    rw [e, hm _ _ cP]
  have bidem : (p 64 2 * E p) * (p 64 2 * E p) = p 64 2 * E p := by
    rw [hm _ _ cb, hp.idem]
  rw [w1, w2, mul_assoc, ← mul_assoc (p 64 2 * E p), bidem, ← mul_assoc]
  exact hc

end Hmps
