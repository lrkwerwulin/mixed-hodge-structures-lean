import CodexAIGCCoefficientPureTensorCoherenceMorphisms
import CodexAIGCCoefficientHodgeNumbers
import CodexAIGCRealHomHodgeNumbers
import Mathlib.Algebra.Module.ULift

/-! The original coefficient scalar module is the tensor unit of type (0,0).
A universe-compatible lift is used only to bundle the actual scalar module;
all unitor maps are original-coefficient linear maps. -/
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
namespace CoefficientTensor
variable (R : Type*) [CommRing R] [Algebra R ℝ]

def unitBasis : ULift.{u} R ≃ₗ[R] R := ULift.moduleEquiv

def unitRealEquiv : ℝ ⊗[R] (ULift.{u} R) ≃ₗ[ℝ] ℝ :=
  ((unitBasis R).baseChange R ℝ).trans (TensorProduct.AlgebraTensorModule.rid R ℝ ℝ)

def scalarUnit : CoefficientHodgeStructure R (ULift.{u} R) where
  realHodge := (RealHodgeStructure.concentratedZero ℝ).transport (unitRealEquiv R).symm

theorem scalarUnit_component_normalized (i : ℤ × ℤ) :
    ((scalarUnit.{u} R).realHodge.component i).map
      ((unitRealEquiv R).toLinearMap.baseChange ℂ) =
      if i=(0,0) then (⊤ : Submodule ℂ (RealComplexification.Carrier ℝ)) else ⊥ := by
  change ((if i=(0,0) then (⊤ : Submodule ℂ (RealComplexification.Carrier ℝ)) else ⊥).map
    ((unitRealEquiv R).symm.toLinearMap.baseChange ℂ)).map
      ((unitRealEquiv R).toLinearMap.baseChange ℂ) = _
  rw [← Submodule.map_comp,← LinearMap.baseChange_comp]
  have he : (unitRealEquiv R).toLinearMap.comp (unitRealEquiv R).symm.toLinearMap = LinearMap.id := by
    ext
    simp
  rw [he,LinearMap.baseChange_id,Submodule.map_id]
variable {R} {V : Type*} [AddCommGroup V] [Module R V]

def unitLidEquiv : (ULift.{u} R ⊗[R] V) ≃ₗ[R] V :=
  (TensorProduct.congr (unitBasis R) (LinearEquiv.refl R V)).trans (TensorProduct.lid R V)

def unitRidEquiv : (V ⊗[R] ULift.{u} R) ≃ₗ[R] V :=
  (TensorProduct.comm R V (ULift.{u} R)).trans unitLidEquiv

theorem unitRealEquiv_lid :
    (TensorProduct.lid ℝ (ℝ ⊗[R] V)).toLinearMap.comp
      ((TensorProduct.map (unitRealEquiv R).toLinearMap LinearMap.id).comp
        (realEquiv (R:=R) (V:=ULift.{u} R) (U:=V)).toLinearMap) =
      (unitLidEquiv (R:=R) (V:=V)).toLinearMap.baseChange ℝ := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
  | tmul q v =>
    simp [unitLidEquiv,unitRealEquiv,unitBasis,realEquiv,
      TensorProduct.AlgebraTensorModule.rid,Algebra.smul_def]
    have ha : a ⊗ₜ[R] v = a • (1 ⊗ₜ[R] v) := by
      simp only [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [← algebraMap_smul ℝ q.down (a ⊗ₜ[R] v),ha,smul_smul]

end CoefficientTensor
namespace CoefficientHodgeMorphism
variable {R V : Type*} [CommRing R] [Algebra R ℝ]
  [AddCommGroup V] [Module R V] [Module.Finite R V]

def tensorLid (H : CoefficientHodgeStructure R V) :
    CoefficientHodgeMorphism ((CoefficientTensor.scalarUnit R).tensor H) H := by
  let e := CoefficientTensor.realEquiv (R:=R) (V:=ULift.{u} R) (U:=V)
  let d := RealHodgeMorphism.transportInv (RealHodgeStructure.concentratedZero ℝ)
    (CoefficientTensor.unitRealEquiv R).symm
  let t := (RealHodgeMorphism.tensorLid H.realHodge).comp
    ((d.tensor (RealHodgeMorphism.id H.realHodge)).comp
      (RealHodgeMorphism.transportInv
        ((CoefficientTensor.scalarUnit R).realHodge.tensor H.realHodge) e.symm))
  have he : t.linear = (CoefficientTensor.unitLidEquiv (R:=R) (V:=V)).toLinearMap.baseChange ℝ := by
    dsimp [t,d,RealHodgeMorphism.comp,RealHodgeMorphism.tensor,
      RealHodgeMorphism.id,RealHodgeMorphism.transportInv,
      RealHodgeMorphism.equivInverse,RealHodgeMorphism.tensorLid,
      RealHodgeMorphism.ofTensor]
    exact CoefficientTensor.unitRealEquiv_lid
  refine ⟨(CoefficientTensor.unitLidEquiv (R:=R) (V:=V)).toLinearMap,?_⟩
  intro i
  have ht := t.preserves i
  rw [he] at ht
  exact ht

def tensorLidInv (H : CoefficientHodgeStructure R V) :
    CoefficientHodgeMorphism H ((CoefficientTensor.scalarUnit R).tensor H) :=
  equivInverse (CoefficientTensor.unitLidEquiv (R:=R) (V:=V)) (tensorLid H).preserves

def tensorRid (H : CoefficientHodgeStructure R V) :
    CoefficientHodgeMorphism (H.tensor (CoefficientTensor.scalarUnit R)) H :=
  (tensorLid H).comp (tensorComm H (CoefficientTensor.scalarUnit R))

def tensorRidInv (H : CoefficientHodgeStructure R V) :
    CoefficientHodgeMorphism H (H.tensor (CoefficientTensor.scalarUnit R)) :=
  equivInverse (CoefficientTensor.unitRidEquiv (R:=R) (V:=V)) (tensorRid H).preserves
end CoefficientHodgeMorphism

namespace CoefficientTensor
variable (R : Type*) [CommRing R] [Algebra R ℝ]

theorem scalarUnit_hodgePolynomial : (scalarUnit.{u} R).hodgePolynomial = 1 := by
  change ((RealHodgeStructure.concentratedZero ℝ).transport (unitRealEquiv R).symm).hodgePolynomial = 1
  rw [RealHodgeStructure.transport_hodgePolynomial]
  ext i
  rcases i with ⟨p,q⟩
  rw [RealHodgeStructure.hodgePolynomial_apply]
  change ((RealHodgeStructure.concentratedZero ℝ).hodgeNumber p q : ℤ) =
    (Finsupp.single (0,0) (1:ℤ)) (p,q)
  by_cases hi : (p,q)=(0,0)
  · have hp : p=0 := congrArg Prod.fst hi
    have hq : q=0 := congrArg Prod.snd hi
    subst p; subst q
    have hd : Module.finrank ℂ (RealComplexification.Carrier ℝ)=1 := by
      rw [RealComplexification.scalarEquiv.finrank_eq]
      exact CommSemiring.finrank_self ℂ
    simp [RealHodgeStructure.hodgeNumber,RealHodgeStructure.concentratedZero,
      finrank_top,hd]
  · change (Module.finrank ℂ ((RealHodgeStructure.concentratedZero ℝ).component (p,q)) : ℤ) = _
    rw [show (RealHodgeStructure.concentratedZero ℝ).component (p,q) = ⊥ from if_neg hi]
    simp [hi]
end CoefficientTensor
end CodexAIGC.MixedHodge