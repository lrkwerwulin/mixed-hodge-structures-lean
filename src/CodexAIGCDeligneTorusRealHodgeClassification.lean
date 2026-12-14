import CodexAIGCDeligneTorusRealRepresentationEquiv
import CodexAIGCDeligneTorusRealPointAction

/-! Finite-dimensional actual real Hopf comodules classify literal real
Hodge structures on the same carrier. The real point action is evaluation
of the real coaction. Identification with the Weil restriction functor
on arbitrary real algebras is a separate coordinate-model obligation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
universe u
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus
variable {V : Type u} [AddCommGroup V] [Module ℝ V]

namespace RealComodule
variable (C : RealComodule V)

def realPointAction : ℂˣ →* (V ≃ₗ[ℝ] V) :=
  C.toDescendedRepresentation.realPointAction

def evaluatedCoaction (z : ℂˣ) : V →ₗ[ℝ] V :=
  (TensorProduct.lid ℝ V).toLinearMap.comp
    (((realPointEvaluation z).toLinearMap.rTensor V).comp C.coaction)

theorem realPointEvaluation_tensor_square (z : ℂˣ) (t : realCoordinates ⊗[ℝ] V) :
    RealComplexification.realEmbedding V
      (TensorProduct.lid ℝ V ((realPointEvaluation z).toLinearMap.rTensor V t)) =
    TensorProduct.lid ℂ (RealComplexification.Carrier V)
      ((evaluation (realPointEmbedding z)).toLinearMap.rTensor
        (RealComplexification.Carrier V) (realRepresentationTensorEmbedding t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero,LinearEquiv.map_zero]
  | add x y hx hy => simp only [LinearMap.map_add,LinearEquiv.map_add,hx,hy]
  | tmul a v =>
    simp only [LinearMap.rTensor_tmul,TensorProduct.lid_tmul,
      realRepresentationTensorEmbedding_tmul]
    rw [(RealComplexification.realEmbedding V).map_smul]
    change (realPointEvaluation z a : ℂ) • RealComplexification.realEmbedding V v = _
    rw [realPointEvaluation_complexification]
    rfl

theorem realPointAction_eq_evaluatedCoaction (z : ℂˣ) :
    (C.realPointAction z).toLinearMap = C.evaluatedCoaction z := by
  apply LinearMap.ext
  intro v
  apply RealComplexification.realEmbedding_injective
  change RealComplexification.realEmbedding V
    (RealComplexification.descentLinear
      (C.toRepresentation.pointAction (realPointEmbedding z)).toLinearMap v) = _
  rw [RealComplexification.realEmbedding_descentLinear
    (C.toRepresentation.pointAction (realPointEmbedding z)).toLinearMap
    (fun x => C.toDescendedRepresentation.realPointAction_conjugation z x) v]
  change TensorProduct.lid ℂ (RealComplexification.Carrier V)
    ((evaluation (realPointEmbedding z)).toLinearMap.rTensor
      (RealComplexification.Carrier V)
        (C.nativeCoaction (RealComplexification.realEmbedding V v))) = _
  rw [C.nativeCoaction_realEmbedding]
  exact (realPointEvaluation_tensor_square z (C.coaction v)).symm

theorem realPointAction_baseChange (z : ℂˣ) :
    (C.realPointAction z).toLinearMap.baseChange ℂ =
      (C.toRepresentation.pointAction (realPointEmbedding z)).toLinearMap :=
  C.toDescendedRepresentation.realPointAction_baseChange z

variable [FiniteDimensional ℝ V]

def toRealHodgeStructure : RealHodgeStructure V :=
  C.toDescendedRepresentation.toRealHodgeStructure

theorem component_point_eigenspace (p q : ℤ) (x : RealComplexification.Carrier V) :
    x ∈ C.toRealHodgeStructure.component (p,q) ↔ ∀ z : Points,
      C.toRepresentation.pointAction z x =
        ((z.1 : ℂ)^(-p) * (z.2 : ℂ)^(-q)) • x :=
  C.toRepresentation.component_point_eigenspace p q x

theorem component_realPointAction (p q : ℤ) (x : RealComplexification.Carrier V)
    (hx : x ∈ C.toRealHodgeStructure.component (p,q)) (z : ℂˣ) :
    ((C.realPointAction z).toLinearMap.baseChange ℂ) x =
      ((z : ℂ)^(-p) * (star z : ℂˣ)^(-q)) • x := by
  rw [C.realPointAction_baseChange]
  exact (C.component_point_eigenspace p q x).mp hx (realPointEmbedding z)

def weightPart (k : ℤ) : Submodule ℝ V := C.toRealHodgeStructure.weightPart k

theorem weightParts_isInternal : DirectSum.IsInternal C.weightPart :=
  C.toRealHodgeStructure.weightParts_isInternal

theorem weightPart_complexification (k : ℤ) :
    (C.weightPart k).baseChange ℂ = C.toRealHodgeStructure.complexWeight k :=
  C.toRealHodgeStructure.weightPart_complexification k

end RealComodule

variable [FiniteDimensional ℝ V]

def realComoduleRealHodgeEquiv : RealComodule V ≃ RealHodgeStructure V :=
  realComoduleDescendedRepresentationEquiv.trans descendedRepresentationRealHodgeEquiv

end CodexAIGC.MixedHodge.ComplexDeligneTorus
