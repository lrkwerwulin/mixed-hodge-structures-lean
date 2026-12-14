import CodexAIGCCoefficientFlatness
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.Coefficient
variable {R : Type*} [CommRing R] [IsDomain R]
variable {V U : Type*} [AddCommGroup V] [Module R V] [Module.FinitePresentation R V]
  [AddCommGroup U] [Module R U]

/-- Finite presentation, including torsion, gives the actual fraction-field Hom comparison. -/
def fractionHomBaseChangeEquiv :
    FractionRing R ⊗[R] (V →ₗ[R] U) ≃ₗ[FractionRing R]
      ((FractionRing R ⊗[R] V) →ₗ[FractionRing R] FractionRing R ⊗[R] U) := by
  let S := nonZeroDivisors R
  let f := TensorProduct.mk R (FractionRing R) V 1
  let g := TensorProduct.mk R (FractionRing R) U 1
  let h := IsLocalizedModule.mapExtendScalars S f g (FractionRing R)
  exact (IsLocalizedModule.isBaseChange S (FractionRing R) h).equiv


variable {K : Type*} [Field K] [Algebra R K] [FaithfulSMul R K]

def fieldHomBaseChangeEquiv :
    K ⊗[R] (V →ₗ[R] U) ≃ₗ[K] ((K ⊗[R] V) →ₗ[K] K ⊗[R] U) := by
  let F := FractionRing R
  letI : Algebra F K := FractionRing.liftAlgebra R K
  letI : IsScalarTower R F K := FractionRing.isScalarTower_liftAlgebra R K
  let cH := TensorProduct.AlgebraTensorModule.cancelBaseChange R F K K (V →ₗ[R] U)
  let cV := TensorProduct.AlgebraTensorModule.cancelBaseChange R F K K V
  let cU := TensorProduct.AlgebraTensorModule.cancelBaseChange R F K K U
  let ef := fractionHomBaseChangeEquiv (R := R) (V := V) (U := U)
  let ek := ((TensorProduct.isBaseChange F (F ⊗[R] V) K).linearMapLeftRight
    (TensorProduct.isBaseChange F (F ⊗[R] U) K)).equiv
  exact cH.symm.trans
    ((ef.baseChange F K _ _).trans
      (ek.trans (LinearEquiv.arrowCongr cV cU)))
end CodexAIGC.MixedHodge.Coefficient