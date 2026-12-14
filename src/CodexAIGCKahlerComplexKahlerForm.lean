import CodexAIGCKahlerComplexFrame
import Mathlib.Tactic.Module

/-! Actual complex exterior polarization of the paired-frame Kähler form.
This module is prepared and awaits compilation. -/
noncomputable section
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- The actual complex exterior Kähler form of the complexified real frame. -/
def complexFrameKahlerForm (b : PairedFrame n M) : ExteriorAlgebra ℂ (Carrier M) :=
  ∑ a : Fin n, ExteriorAlgebra.ι ℂ (complexFrameBasis b (a,0)) *
    ExteriorAlgebra.ι ℂ (complexFrameBasis b (a,1))

/-- Polarization is an equality in the actual exterior algebra, with its genuine
alternating multiplication. -/
theorem polarized_pair_wedge (b : PairedFrame n M) (a : Fin n) :
    ExteriorAlgebra.ι ℂ (holomorphicFrame b a) *
      ExteriorAlgebra.ι ℂ (antiholomorphicFrame b a) =
    (2 * Complex.I) • (ExteriorAlgebra.ι ℂ (complexFrameBasis b (a,0)) *
      ExteriorAlgebra.ι ℂ (complexFrameBasis b (a,1))) := by
  have hswap : ExteriorAlgebra.ι ℂ (complexFrameBasis b (a,1)) *
      ExteriorAlgebra.ι ℂ (complexFrameBasis b (a,0)) =
      -(ExteriorAlgebra.ι ℂ (complexFrameBasis b (a,0)) *
        ExteriorAlgebra.ι ℂ (complexFrameBasis b (a,1))) := by
    have h := ExteriorAlgebra.ι_add_mul_swap (R := ℂ) (M := Carrier M)
      (complexFrameBasis b (a,1)) (complexFrameBasis b (a,0))
    exact eq_neg_of_add_eq_zero_left h
  rw [holomorphicFrame, antiholomorphicFrame, map_sub, map_add, map_smul]
  simp only [sub_mul, mul_add, mul_smul_comm, smul_mul_assoc,
    ExteriorAlgebra.ι_sq_zero, smul_zero, sub_zero, hswap, smul_neg]
  module

/-- The sum of the actual (holomorphic, antiholomorphic) wedge pairs is precisely
2i times the complexified real paired-frame Kähler form. -/
theorem polarized_kahler_form (b : PairedFrame n M) :
    (∑ a : Fin n, ExteriorAlgebra.ι ℂ (holomorphicFrame b a) *
      ExteriorAlgebra.ι ℂ (antiholomorphicFrame b a)) =
    (2 * Complex.I) • complexFrameKahlerForm b := by
  simp only [polarized_pair_wedge, complexFrameKahlerForm, Finset.smul_sum]

end CodexAIGC.MixedHodge.KahlerCovectorOperators