import QI1.Lower
import QI1.Upper

/-! # Main theorem -/

noncomputable section
namespace QI1

/-- The finite formula `ρ` solves the problem. -/
theorem solves_rho : Solves rho := by
  intro d _ hd
  refine ⟨⟨?_, fun a h0 hDNN hdist => A_admissible hd h0 hDNN hdist⟩, fun s hs => U_sharp hd hs⟩
  rw [rho_eq]; exact Real.sqrt_nonneg _

end QI1
