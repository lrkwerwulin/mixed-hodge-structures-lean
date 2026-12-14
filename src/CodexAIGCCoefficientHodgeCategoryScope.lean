import CodexAIGCCoefficientHodgeAbelian
import Mathlib.RingTheory.PrincipalIdealDomain

noncomputable section
universe u
namespace CodexAIGC.MixedHodge.Coefficient
open CategoryTheory

/-- The integral category retains finite torsion modules as actual objects. -/
@[implicit_reducible] def integerHodgeCategoryAbelian : Abelian (CoefficientHodgeCat.{u} ℤ) := inferInstance

/-- A faithfully embedded coefficient field needs no additional Noetherian assumption. -/
@[implicit_reducible] def fieldHodgeCategoryAbelian (K : Type*) [Field K] [Algebra K ℝ] [FaithfulSMul K ℝ] :
    Abelian (CoefficientHodgeCat.{u} K) := inferInstance

/-- Literal Noetherian subrings of the reals satisfy the proved category theorem. -/
@[implicit_reducible] def subringHodgeCategoryAbelian (R : Subring ℝ) [IsNoetherianRing R] :
    Abelian (CoefficientHodgeCat.{u} R) := inferInstance
end CodexAIGC.MixedHodge.Coefficient