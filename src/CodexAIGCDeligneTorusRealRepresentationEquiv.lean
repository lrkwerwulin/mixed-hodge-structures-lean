import CodexAIGCDeligneTorusRealComoduleComplexification

/-! Effective descent is an actual equivalence between real Hopf
comodules on V and conjugation-compatible native complex Hopf comodules
on C tensor R V. Both coaction laws are derived under scalar extension. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
universe u
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus
variable {V : Type u} [AddCommGroup V] [Module ℝ V]

namespace RealComodule
variable (C : RealComodule V)

theorem nativeCoaction_coassoc :
    (TensorProduct.assoc ℂ CoordinateAlgebra CoordinateAlgebra
      (RealComplexification.Carrier V)).toLinearMap.comp
      (((Coalgebra.comul (R := ℂ) (A := CoordinateAlgebra)).rTensor
        (RealComplexification.Carrier V)).comp C.nativeCoaction) =
    (C.nativeCoaction.lTensor CoordinateAlgebra).comp C.nativeCoaction := by
  let left := (TensorProduct.assoc ℂ CoordinateAlgebra CoordinateAlgebra
    (RealComplexification.Carrier V)).toLinearMap.comp
      (((Coalgebra.comul (R := ℂ) (A := CoordinateAlgebra)).rTensor
        (RealComplexification.Carrier V)).comp C.nativeCoaction)
  let right := (C.nativeCoaction.lTensor CoordinateAlgebra).comp C.nativeCoaction
  change left = right
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero]
  | add x y hx hy => simp only [LinearMap.map_add,hx,hy]
  | tmul z v =>
    have hz : z ⊗ₜ[ℝ] v = z • RealComplexification.realEmbedding V v := by
      simp only [RealComplexification.realEmbedding_apply,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [hz,left.map_smul,right.map_smul]
    exact congrArg (fun t => z • t) (C.nativeCoaction_coassoc_realEmbedding v)

theorem nativeCounit_tensor_square (t : realCoordinates ⊗[ℝ] V) :
    TensorProduct.lid ℂ (RealComplexification.Carrier V)
      ((Coalgebra.counit (R := ℂ) (A := CoordinateAlgebra)).rTensor
        (RealComplexification.Carrier V) (realRepresentationTensorEmbedding t)) =
    RealComplexification.realEmbedding V
      (TensorProduct.lid ℝ V (realCoordinateCounit.rTensor V t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero,LinearEquiv.map_zero]
  | add x y hx hy => simp only [LinearMap.map_add,LinearEquiv.map_add,hx,hy]
  | tmul a v =>
    simp only [LinearMap.rTensor_tmul,TensorProduct.lid_tmul,
      realRepresentationTensorEmbedding_tmul]
    rw [(RealComplexification.realEmbedding V).map_smul]
    change _ = (realCoordinateCounit a : ℂ) • RealComplexification.realEmbedding V v
    rw [realCoordinateCounit_complexification]

theorem nativeCoaction_counit_realEmbedding (v : V) :
    TensorProduct.lid ℂ (RealComplexification.Carrier V)
      ((Coalgebra.counit (R := ℂ) (A := CoordinateAlgebra)).rTensor
        (RealComplexification.Carrier V) (C.nativeCoaction (RealComplexification.realEmbedding V v))) =
    RealComplexification.realEmbedding V v := by
  rw [C.nativeCoaction_realEmbedding,nativeCounit_tensor_square]
  exact congrArg (RealComplexification.realEmbedding V) (LinearMap.congr_fun C.counit v)

theorem nativeCoaction_counit :
    (TensorProduct.lid ℂ (RealComplexification.Carrier V)).toLinearMap.comp
      (((Coalgebra.counit (R := ℂ) (A := CoordinateAlgebra)).rTensor
        (RealComplexification.Carrier V)).comp C.nativeCoaction) = LinearMap.id := by
  let left := (TensorProduct.lid ℂ (RealComplexification.Carrier V)).toLinearMap.comp
    (((Coalgebra.counit (R := ℂ) (A := CoordinateAlgebra)).rTensor
      (RealComplexification.Carrier V)).comp C.nativeCoaction)
  change left = LinearMap.id
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact left.map_zero
  | add x y hx hy => simp only [LinearMap.map_add,LinearMap.id_apply,hx,hy]
  | tmul z v =>
    have hz : z ⊗ₜ[ℝ] v = z • RealComplexification.realEmbedding V v := by
      simp only [RealComplexification.realEmbedding_apply,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    change left (z ⊗ₜ[ℝ] v) = z ⊗ₜ[ℝ] v
    rw [hz,left.map_smul]
    exact congrArg (fun t => z • t) (C.nativeCoaction_counit_realEmbedding v)

def toRepresentation : Representation (V := RealComplexification.Carrier V) where
  coaction := C.nativeCoaction
  coassoc := C.nativeCoaction_coassoc
  counit := C.nativeCoaction_counit

def toDescendedRepresentation : DescendedRepresentation (V := V) :=
  ⟨C.toRepresentation,C.nativeCoaction_conjugation⟩

theorem ext_coaction {C D : RealComodule V} (h : C.coaction = D.coaction) : C = D := by
  cases C
  cases D
  cases h
  rfl

theorem toDescendedRepresentation_toRealComodule :
    C.toDescendedRepresentation.toRealComodule = C := by
  apply ext_coaction
  apply LinearMap.ext
  intro v
  apply realRepresentationTensorEmbedding_injective
  change realRepresentationTensorEmbedding (C.toDescendedRepresentation.realCoaction v) = _
  rw [DescendedRepresentation.realCoaction_inclusion C.toDescendedRepresentation v]
  exact C.nativeCoaction_realEmbedding v

end RealComodule

theorem representation_ext_coaction
    {C D : Representation (V := RealComplexification.Carrier V)}
    (h : C.coaction = D.coaction) : C = D := by
  cases C
  cases D
  cases h
  rfl

namespace DescendedRepresentation
variable (D : DescendedRepresentation (V := V))

theorem toRealComodule_toDescendedRepresentation :
    D.toRealComodule.toDescendedRepresentation = D := by
  apply Subtype.ext
  apply representation_ext_coaction
  apply LinearMap.ext
  intro x
  exact D.realCoaction_complexification x

end DescendedRepresentation

def realComoduleDescendedRepresentationEquiv :
    RealComodule V ≃ DescendedRepresentation (V := V) where
  toFun := RealComodule.toDescendedRepresentation
  invFun := DescendedRepresentation.toRealComodule
  left_inv := RealComodule.toDescendedRepresentation_toRealComodule
  right_inv := DescendedRepresentation.toRealComodule_toDescendedRepresentation

end CodexAIGC.MixedHodge.ComplexDeligneTorus

