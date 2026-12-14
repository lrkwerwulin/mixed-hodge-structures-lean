import CodexAIGCCochainTensorCoordinates
import CodexAIGCBifilteredTensor
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open CategoryTheory HomologicalComplex Complexification
open scoped TensorProduct DirectSum
namespace FilteredRationalCochainComplex

/-- Genuine complexification of the actual rational tensor total term. -/
def tensorScalarCoordinates (C D : FilteredRationalCochainComplex.{0}) (n : ℤ) :
    Carrier ((CochainTensor.complex C.complex D.complex).X n) ≃ₗ[ℂ]
      (CochainTensor.complex C.complexifiedComplex D.complexifiedComplex).X n :=
  ((CochainTensor.coordinates C.complex D.complex n).baseChange ℚ ℂ _ _).trans
    ((TensorProduct.directSumRight ℚ ℂ ℂ
      (fun ij : CochainTensor.DegreeIndex n => (C.complex.X ij.val.1) ⊗[ℚ] (D.complex.X ij.val.2))).trans
      ((DirectSum.congrLinearEquiv (fun ij : CochainTensor.DegreeIndex n =>
        tensorComplexificationEquiv (V := C.complex.X ij.val.1) (U := D.complex.X ij.val.2))).trans
        (CochainTensor.coordinates C.complexifiedComplex D.complexifiedComplex n).symm))

@[simp] theorem tensorScalarCoordinates_generator (C D : FilteredRationalCochainComplex.{0})
    (n : ℤ) (ij : CochainTensor.DegreeIndex n) (z : ℂ)
    (x : C.complex.X ij.val.1) (y : D.complex.X ij.val.2) :
    C.tensorScalarCoordinates D n
      (z ⊗ₜ[ℚ] (HomologicalComplex.ιTensorObj C.complex D.complex ij.val.1 ij.val.2 n ij.property).hom
        (x ⊗ₜ[ℚ] y)) =
      (HomologicalComplex.ιTensorObj C.complexifiedComplex D.complexifiedComplex
        ij.val.1 ij.val.2 n ij.property).hom ((z ⊗ₜ[ℚ] x) ⊗ₜ[ℂ] (1 ⊗ₜ[ℚ] y)) := by
  apply (CochainTensor.coordinates C.complexifiedComplex D.complexifiedComplex n).injective
  simp [tensorScalarCoordinates,CochainTensor.coordinates_inclusion,
    DirectSum.coe_congrLinearEquiv,DirectSum.lmap_lof]
  exact (CochainTensor.coordinates C.complexifiedComplex D.complexifiedComplex n).apply_symm_apply _
/-- The scalar total comparison commutes with every actual summand inclusion. -/
theorem tensorScalarCoordinates_inclusion (C D : FilteredRationalCochainComplex.{0})
    (n : ℤ) (ij : CochainTensor.DegreeIndex n) :
    (C.tensorScalarCoordinates D n).toLinearMap.comp
      ((HomologicalComplex.ιTensorObj C.complex D.complex ij.val.1 ij.val.2 n ij.property).hom.baseChange ℂ) =
    (HomologicalComplex.ιTensorObj C.complexifiedComplex D.complexifiedComplex
      ij.val.1 ij.val.2 n ij.property).hom.comp
      (tensorComplexificationEquiv (V := C.complex.X ij.val.1) (U := D.complex.X ij.val.2)).toLinearMap := by
  apply LinearMap.ext
  intro v
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul z t =>
    change C.tensorScalarCoordinates D n
      (z ⊗ₜ[ℚ] (HomologicalComplex.ιTensorObj C.complex D.complex ij.val.1 ij.val.2 n ij.property).hom t) =
      (HomologicalComplex.ιTensorObj C.complexifiedComplex D.complexifiedComplex
        ij.val.1 ij.val.2 n ij.property).hom (tensorComplexificationEquiv (z ⊗ₜ[ℚ] t))
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simpa only [tensorComplexificationEquiv_tmul] using C.tensorScalarCoordinates_generator D n ij z x y
    | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,hx,hy]
  | add x y hx hy => simp only [map_add,hx,hy]

end FilteredRationalCochainComplex
end CodexAIGC.MixedHodge


