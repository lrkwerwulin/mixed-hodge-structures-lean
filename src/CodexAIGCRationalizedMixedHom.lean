import CodexAIGCCoefficientHomBaseChange
import CodexAIGCRationalizedMixedSubquotients
import CodexAIGCFieldMixedHom
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
variable {R : Subring ℝ} [IsNoetherianRing R]
  {K : Type*} [Field K] [Algebra R K] [Algebra K ℝ]
  [IsScalarTower R K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [IsScalarTower R K ℂ] {e : K ≃ₐ[R] R ⊗[ℤ] ℚ}
variable {V U : Type*} [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]

/-- Actual R-linear Hom with its finite presentation scalar comparison.
The source and target are not assumed free or torsion-free. -/
def RationalizedCoefficientMixedHodgeStructure.hom
    (H : RationalizedCoefficientMixedHodgeStructure R K e V)
    (G : RationalizedCoefficientMixedHodgeStructure R K e U) :
    RationalizedCoefficientMixedHodgeStructure R K e (V →ₗ[R] U) where
  fieldHodge := by
    letI : Module.FinitePresentation R V := Module.finitePresentation_of_finite R V
    exact (H.fieldHodge.hom G.fieldHodge).transport Coefficient.fieldHomBaseChangeEquiv

end CodexAIGC.MixedHodge