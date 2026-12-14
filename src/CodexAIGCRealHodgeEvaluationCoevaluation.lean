import CodexAIGCRealHodgeClosedCategory
import Mathlib.LinearAlgebra.Coevaluation

noncomputable section
universe u
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open RealComplexification
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

namespace RealHodgeMorphism

def transportMap (H : RealHodgeStructure V) (e : V ≃ₗ[ℝ] U) :
    RealHodgeMorphism H (H.transport e) where
  linear := e.toLinearMap
  preserves := by intro i; exact le_rfl

def transportInv (H : RealHodgeStructure V) (e : V ≃ₗ[ℝ] U) :
    RealHodgeMorphism (H.transport e) H := equivInverse e (transportMap H e).preserves

/-- A genuine real vector of type (0,0) induces the actual scalar-to-vector morphism. -/
def classMorphism (H : RealHodgeStructure V) (v : V)
    (hv : (1 : ℂ) ⊗ₜ[ℝ] v ∈ H.component (0,0)) :
    RealHodgeMorphism (RealHodgeStructure.concentratedZero ℝ) H where
  linear := LinearMap.toSpanSingleton ℝ V v
  preserves := by
    intro i y hy
    obtain ⟨x,hx,rfl⟩ := hy
    by_cases hi : i=(0,0)
    · subst i
      clear hx
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simpa only [map_add] using (H.component (0,0)).add_mem hx hy
      | tmul z r =>
        have h := (H.component (0,0)).smul_mem (z * (r : ℂ)) hv
        simpa [LinearMap.baseChange_tmul,LinearMap.toSpanSingleton_apply,
          TensorProduct.tmul_smul,TensorProduct.smul_tmul',mul_comm] using h
    · have hx0 : x=0 := by simpa [RealHodgeStructure.concentratedZero,hi] using hx
      subst x
      simp
end RealHodgeMorphism

namespace RealComplexification

theorem contractLeft_complexification (a : Carrier (Module.Dual ℝ V)) (x : Carrier V) :
    scalarEquiv ((contractLeft ℝ V).baseChange ℂ
      (tensorComplexificationEquiv.symm (a ⊗ₜ[ℂ] x))) = dualComplexificationEquiv a x := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [TensorProduct.add_tmul,map_add,LinearMap.add_apply,ha,hb]
  | tmul z f =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
    | tmul w v => simp [tensorComplexificationEquiv_symm_tmul,scalarEquiv,
        contractLeft_apply,mul_comm]
end RealComplexification

namespace RealHodgeStructure

def evaluation (H : RealHodgeStructure V) :
    RealHodgeMorphism (H.dual.tensor H) (concentratedZero ℝ) :=
  RealHodgeMorphism.ofTensor H.dual H (concentratedZero ℝ) (contractLeft ℝ V)
    (by
      intro i j a ha x hx
      let d := (i.1+j.1,i.2+j.2)
      by_cases h : d=(0,0)
      · rw [show (i.1+j.1,i.2+j.2)=(0,0) from h]; simp [concentratedZero]
      · have hji : j≠(-i.1,-i.2) := by
          intro he; apply h; dsimp [d]; rw [he]; simp
        have hle : H.component j ≤ H.dualOthers i := by
          unfold dualOthers
          exact le_iSup_of_le j (le_iSup_of_le hji le_rfl)
        have hx' : x∈H.dualOthers i := hle hx
        have hz := (mem_realDualAnnihilator (H.dualOthers i) a).mp ha x hx'
        have heq : (contractLeft ℝ V).baseChange ℂ
            (RealComplexification.tensorComplexificationEquiv.symm (a ⊗ₜ[ℂ] x))=0 := by
          apply scalarEquiv.injective
          simpa only [map_zero,RealComplexification.contractLeft_complexification] using hz
        simp [heq,concentratedZero])

@[simp] theorem evaluation_linear (H : RealHodgeStructure V) :
    H.evaluation.linear=contractLeft ℝ V := rfl

theorem real_identityTensor_coevaluation :
    (TensorProduct.comm ℝ (Module.Dual ℝ V) V) ((dualTensorHomEquiv ℝ V V).symm LinearMap.id) =
      _root_.coevaluation ℝ V 1 := by
  apply (TensorProduct.comm ℝ V (Module.Dual ℝ V)).injective
  simp only [TensorProduct.comm_comm]
  apply (dualTensorHomEquiv ℝ V V).injective
  rw [LinearEquiv.apply_symm_apply,_root_.coevaluation_apply_one,map_sum,map_sum]
  apply LinearMap.ext
  intro x
  simp only [TensorProduct.comm_tmul,dualTensorHomEquiv,dualTensorHomEquivOfBasis_apply,
    LinearMap.sum_apply,dualTensorHom_apply,LinearMap.id_apply]
  exact (Module.Basis.ofVectorSpace ℝ V).sum_repr x |>.symm

theorem identity_hom_component (H : RealHodgeStructure V) :
    (1 : ℂ) ⊗ₜ[ℝ] (LinearMap.id : V →ₗ[ℝ] V)∈(H.hom H).component (0,0) := by
  rw [H.hom_component_iff]
  intro i x hx
  simpa using hx

def coevaluation (H : RealHodgeStructure V) :
    RealHodgeMorphism (concentratedZero ℝ) (H.tensor H.dual) :=
  (RealHodgeMorphism.tensorComm H.dual H).comp
    ((RealHodgeMorphism.transportInv (H.dual.tensor H) (dualTensorHomEquiv ℝ V V)).comp
      (RealHodgeMorphism.classMorphism (H.hom H) LinearMap.id H.identity_hom_component))

@[simp] theorem coevaluation_linear (H : RealHodgeStructure V) :
    H.coevaluation.linear=_root_.coevaluation ℝ V := by
  apply LinearMap.ext_ring
  change (TensorProduct.comm ℝ (Module.Dual ℝ V) V)
    ((dualTensorHomEquiv ℝ V V).symm (LinearMap.toSpanSingleton ℝ (V →ₗ[ℝ] V) LinearMap.id 1)) = _
  simpa using (real_identityTensor_coevaluation (V:=V))
end RealHodgeStructure
end CodexAIGC.MixedHodge