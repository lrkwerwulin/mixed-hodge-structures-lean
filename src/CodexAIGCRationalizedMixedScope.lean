import CodexAIGCRationalizedMixedAbelian
import CodexAIGCCanonicalRationalization
/-! Literal coefficient scope: finite modules over a Noetherian real subring,
with the book's standing hypothesis that its actual R tensor_Z Q is a field.
The original modules and all torsion are retained. -/
noncomputable section
universe u
namespace CodexAIGC.MixedHodge.CanonicalRationalization
variable (R : Subring ℝ) [IsNoetherianRing R] [HasField R]
/-- The actual general-coefficient mixed category with canonical rationalization. -/
abbrev MixedHodgeCat := RationalizedMixedHodgeCat.{u} R (Carrier R) (identification R)
/-- Abelianity follows from actual kernels and cokernels over the original ring. -/
@[implicit_reducible] def mixedHodgeCat_abelian : CategoryTheory.Abelian (MixedHodgeCat.{u} R) := inferInstance
end CodexAIGC.MixedHodge.CanonicalRationalization