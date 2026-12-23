import QI1.Statement
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Powerset

/-!
# The finite radius formula (QI-1)

The three steps are described in the catalogue entry. The definitions use classical choice.
-/

open Finset

noncomputable section
open scoped Classical

namespace QI1

/-! ### Orbits and coefficient spaces -/

/-- Orbit representatives `i = 1, ..., d/2` of `i ~ -i` in `ZMod d`. -/
def orbits (d : ℕ) : Finset ℕ := Finset.Icc 1 (d / 2)

/-- Orbit multiplicity `m_i`: `1` if `2 i = d`, otherwise `2`. -/
def mult (d i : ℕ) : ℕ := if 2 * i = d then 1 else 2

/-- Number of real coefficient columns `n_S = ∑_{i ∈ S} m_i`. -/
def nCols (d : ℕ) (S : Finset ℕ) : ℕ := ∑ i ∈ S, mult d i

/-- The sample `u_z(j) = 1 + ∑_{i ∈ S} (α_i cos(2πij/d) + β_i sin(2πij/d))` with `z_i = (α_i, β_i)`
(step 1, the system `u_z(j)`). -/
def sample (d : ℕ) [NeZero d] (S : Finset ℕ) (z : ℕ → ℝ × ℝ) (j : ZMod d) : ℝ :=
  1 + ∑ i ∈ S, ((z i).1 * Real.cos (angle (i : ZMod d) j) + (z i).2 * Real.sin (angle (i : ZMod d) j))

/-- The coefficient space `V_S`: `z_i = 0` off `S`, and `β_i = 0` when `2 i = d`
(step 1; `dim V_S = n_S`). -/
def CoefSpace (d : ℕ) (S : Finset ℕ) : Set (ℕ → ℝ × ℝ) :=
  {z | (∀ i ∉ S, z i = 0) ∧ ∀ i ∈ S, 2 * i = d → (z i).2 = 0}

/-- The factor polytope `P_S = {z ∈ V_S : u_z ≥ 0}` (step 1). -/
def PS (d : ℕ) [NeZero d] (S : Finset ℕ) : Set (ℕ → ℝ × ℝ) :=
  {z | z ∈ CoefSpace d S ∧ ∀ j, 0 ≤ sample d S z j}

/-- The power `e_i(z) = (α_i² + β_i²) / m_i` (step 1). -/
def power (d : ℕ) (z : ℕ → ℝ × ℝ) (i : ℕ) : ℝ := ((z i).1 ^ 2 + (z i).2 ^ 2) / (mult d i : ℝ)

/-- The power vector `e(z)`, zero off `S` (step 1). -/
def evec (d : ℕ) (S : Finset ℕ) (z : ℕ → ℝ × ℝ) : ℕ → ℝ :=
  fun i => if i ∈ S then power d z i else 0

/-! ### Step 1: the vertex set `E_S` -/

/-- A row selection `I` of `n_S` rows whose square system `u_z(j) = 0 (j ∈ I)`, `z ∈ V_S`, has a
unique solution (step 1, "invertible selection of `n_S` rows"). -/
def IsVertexSel (d : ℕ) [NeZero d] (S : Finset ℕ) (I : Finset (ZMod d)) : Prop :=
  I.card = nCols d S ∧ ∃! z, z ∈ CoefSpace d S ∧ ∀ j ∈ I, sample d S z j = 0

/-- The unique solution of the selected system (junk value `0` if there is none)
(step 1). -/
def vertexOf (d : ℕ) [NeZero d] (S : Finset ℕ) (I : Finset (ZMod d)) : ℕ → ℝ × ℝ :=
  if h : ∃! z, z ∈ CoefSpace d S ∧ ∀ j ∈ I, sample d S z j = 0 then h.exists.choose else 0

/-- `E_S`: the power vectors of the nonnegative vertices of invertible `n_S`-row selections
(step 1). -/
def E (d : ℕ) [NeZero d] (S : Finset ℕ) : Finset (ℕ → ℝ) :=
  ((Finset.univ : Finset (ZMod d)).powerset.filter
      (fun I => IsVertexSel d S I ∧ ∀ j, 0 ≤ sample d S (vertexOf d S I) j)).image
    (fun I => evec d S (vertexOf d S I))

/-! ### Step 2: weights and records -/

/-- The pairing `e · w = ∑_{i ∈ S} e_i w_i` (step 2). -/
def dot (S : Finset ℕ) (e w : ℕ → ℝ) : ℝ := ∑ i ∈ S, e i * w i

/-- A weight selection: `R ⊆ E_S` with `|R| = |S|` such that `e · w = 1 (e ∈ R)`, `w` supported on
`S`, has a unique solution (step 2). -/
def IsWeightSel (d : ℕ) [NeZero d] (S : Finset ℕ) (R : Finset (ℕ → ℝ)) : Prop :=
  R ⊆ E d S ∧ R.card = S.card ∧ ∃! w : ℕ → ℝ, (∀ i ∉ S, w i = 0) ∧ ∀ e ∈ R, dot S e w = 1

/-- The unique solution `w` of a weight selection (junk `0` otherwise) (step 2). -/
def weightOf (S : Finset ℕ) (R : Finset (ℕ → ℝ)) : ℕ → ℝ :=
  if h : ∃! w : ℕ → ℝ, (∀ i ∉ S, w i = 0) ∧ ∀ e ∈ R, dot S e w = 1 then h.exists.choose else 0

/-- `λ = ∑ m_i b_i / (1 + n_S)` with `b = 1 + w` (step 2). -/
def lam (d : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  (∑ i ∈ S, (mult d i : ℝ) * (1 + w i)) / (1 + nCols d S)

/-- `y_i = m_i (b_i - λ)` on `S`, and `0` off `S` (step 2).  The `if` makes `y`
supported on `S`; on `S` it is exactly the paper's formula. -/
def yvec (d : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) : ℕ → ℝ :=
  fun i => if i ∈ S then (mult d i : ℝ) * (1 + w i - lam d S w) else 0

/-- The recorded value `D = ∑ m_i b_i² - (∑ m_i b_i)² / (1 + n_S)` (step 2). -/
def Dval (d : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ i ∈ S, (mult d i : ℝ) * (1 + w i) ^ 2 - (∑ i ∈ S, (mult d i : ℝ) * (1 + w i)) ^ 2 / (1 + nCols d S)

/-- A record selection: a weight selection whose solution `w` is positive on `S`, satisfies
`e · w ≤ 1` on `E_S`, and has `y > 0` on `S` (step 2 filter). -/
def IsRecordSel (d : ℕ) [NeZero d] (S : Finset ℕ) (R : Finset (ℕ → ℝ)) : Prop :=
  IsWeightSel d S R ∧ (∀ i ∈ S, 0 < weightOf S R i) ∧
    (∀ e ∈ E d S, dot S e (weightOf S R) ≤ 1) ∧ ∀ i ∈ S, 0 < yvec d S (weightOf S R) i

/-! ### Step 3: the radius -/

/-- All recorded `D` over nonempty `S ⊆ {1, …, d/2}` (step 3). -/
def records (d : ℕ) [NeZero d] : Finset ℝ :=
  ((orbits d).powerset.filter (fun S => S.Nonempty)).biUnion
    (fun S => ((E d S).powerset.filter (fun R => IsRecordSel d S R)).image
      (fun R => Dval d S (weightOf S R)))

/-- `L`, the maximum recorded value (`0` if there is no record) (step 3). -/
def Lmax (d : ℕ) [NeZero d] : ℝ :=
  if h : (records d).Nonempty then (records d).max' h else 0

/-- `ρ_d = √(d / L)` (step 3); the junk value `0` at `d = 0`. -/
def rho (d : ℕ) : ℝ :=
  if h : d = 0 then 0 else haveI : NeZero d := ⟨h⟩; Real.sqrt (d / Lmax d)

/-! ### Auxiliary notation used in the proofs -/

/-- The generator `v(e) = e / (1 + ∑_{j ∈ S} e_j)`. -/
def gen (S : Finset ℕ) (e : ℕ → ℝ) : ℕ → ℝ := fun i => e i / (1 + ∑ j ∈ S, e j)

/-- The set of all generators `v(e)`, `e ∈ E_S`, `S` a nonempty subset of the orbits
(generators). -/
def gens (d : ℕ) [NeZero d] : Set (ℕ → ℝ) :=
  {g | ∃ S ⊆ orbits d, S.Nonempty ∧ ∃ e ∈ E d S, g = gen S e}

/-- Total mass `t = ∑ x_i`. -/
def tot (d : ℕ) (x : ℕ → ℝ) : ℝ := ∑ i ∈ orbits d, x i

/-- `Q(x) = t² + ∑ x_i² / m_i`. -/
def Q (d : ℕ) (x : ℕ → ℝ) : ℝ := tot d x ^ 2 + ∑ i ∈ orbits d, x i ^ 2 / (mult d i : ℝ)

/-- The vector `a(x)_l = 1 - t + ∑ x_i cos(2πil/d)`. -/
def aOf (d : ℕ) [NeZero d] (x : ℕ → ℝ) (l : ZMod d) : ℝ :=
  1 - tot d x + ∑ i ∈ orbits d, x i * Real.cos (angle (i : ZMod d) l)

/-- Cyclic autocorrelation `A_u(i) = ∑_j u_j u_{j+i}` (F4). -/
def autocorr {d : ℕ} [NeZero d] (u : ZMod d → ℝ) (i : ZMod d) : ℝ := ∑ j, u j * u (j + i)

end QI1
