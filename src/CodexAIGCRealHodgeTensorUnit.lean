import CodexAIGCRealHodgeMonoidalHelpers
import Mathlib.Algebra.Module.ULift

noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
namespace RealComplexification
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def scalarEquiv : Carrier ℝ ≃ₗ[ℂ] ℂ := TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ

theorem tensor_lid_tmul (a : Carrier ℝ) (x : Carrier V) :
    (TensorProduct.lid ℝ V).toLinearMap.baseChange ℂ
      (tensorComplexificationEquiv.symm (a ⊗ₜ[ℂ] x))=scalarEquiv a • x := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul z r =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul w v =>
      simp [scalarEquiv,TensorProduct.smul_tmul',TensorProduct.tmul_smul,Algebra.smul_def,mul_assoc]
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,smul_add,hx,hy]
  | add a b ha hb => simp only [TensorProduct.add_tmul,map_add,add_smul,ha,hb]
end RealComplexification

namespace RealHodgeMorphism
open RealComplexification
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

def tensorLid (H : RealHodgeStructure V) :
    RealHodgeMorphism ((RealHodgeStructure.concentratedZero ℝ).tensor H) H :=
  ofTensor (RealHodgeStructure.concentratedZero ℝ) H H (TensorProduct.lid ℝ V).toLinearMap (by
    intro i j a ha x hx
    rw [tensor_lid_tmul]
    by_cases hi : i=(0,0)
    · subst i; simpa using (H.component j).smul_mem (scalarEquiv a) hx
    · have hz : a=0 := by simpa [RealHodgeStructure.concentratedZero,hi] using ha
      rw [hz,map_zero,zero_smul]; exact Submodule.zero_mem _)

def tensorLidInv (H : RealHodgeStructure V) :
    RealHodgeMorphism H ((RealHodgeStructure.concentratedZero ℝ).tensor H) :=
  equivInverse (TensorProduct.lid ℝ V) (tensorLid H).preserves

def tensorRid (H : RealHodgeStructure V) :
    RealHodgeMorphism (H.tensor (RealHodgeStructure.concentratedZero ℝ)) H :=
  (tensorLid H).comp (tensorComm H (RealHodgeStructure.concentratedZero ℝ))

def tensorRidInv (H : RealHodgeStructure V) :
    RealHodgeMorphism H (H.tensor (RealHodgeStructure.concentratedZero ℝ)) :=
  equivInverse (TensorProduct.rid ℝ V) (by
    have he : (tensorRid H).linear=(TensorProduct.rid ℝ V).toLinearMap := by ext x; rfl
    simpa only [he] using (tensorRid H).preserves)

def unitDown : RealHodgeMorphism (RealHodgeStructure.concentratedZero (ULift.{u} ℝ))
    (RealHodgeStructure.concentratedZero ℝ) where
  linear := (ULift.moduleEquiv : ULift.{u} ℝ ≃ₗ[ℝ] ℝ).toLinearMap
  preserves := by intro i; by_cases hi : i=(0,0) <;> simp [RealHodgeStructure.concentratedZero,hi]

def unitUp : RealHodgeMorphism (RealHodgeStructure.concentratedZero ℝ)
    (RealHodgeStructure.concentratedZero (ULift.{u} ℝ)) :=
  equivInverse (ULift.moduleEquiv : ULift.{u} ℝ ≃ₗ[ℝ] ℝ) unitDown.preserves
end RealHodgeMorphism
end CodexAIGC.MixedHodge