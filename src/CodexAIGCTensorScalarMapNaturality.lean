import CodexAIGCTensorScalarComplex
import CodexAIGCBifilteredTensorMaps
import CodexAIGCCochainDirectSumScalar
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory HomologicalComplex Complexification
open scoped TensorProduct DirectSum
variable {C C' D D' : FilteredRationalCochainComplex.{0}}

def actualScalarChainMap (f : C.complex ⟶ C'.complex) :
    C.complexifiedComplex ⟶ C'.complexifiedComplex :=
  ((NativeScalarExtension.actualTensorFunctor (R:=ℚ) (S:=ℂ)).mapHomologicalComplex
    (ComplexShape.up ℤ)).map f

theorem tensorScalarCoordinates_naturality_generator (f : C.complex ⟶ C'.complex)
    (g : D.complex ⟶ D'.complex) (n : ℤ) (ij : CochainTensor.DegreeIndex n)
    (z : ℂ) (x : C.complex.X ij.val.1) (y : D.complex.X ij.val.2) :
    C'.tensorScalarCoordinates D' n
      (((HomologicalComplex.tensorHom f g).f n).hom.baseChange ℂ
        (z ⊗ₜ[ℚ] (ιTensorObj C.complex D.complex ij.val.1 ij.val.2 n ij.property).hom
          (x ⊗ₜ[ℚ] y))) =
      ((HomologicalComplex.tensorHom (actualScalarChainMap f) (actualScalarChainMap g)).f n).hom
        (C.tensorScalarCoordinates D n
          (z ⊗ₜ[ℚ] (ιTensorObj C.complex D.complex ij.val.1 ij.val.2 n ij.property).hom
            (x ⊗ₜ[ℚ] y))) := by
  change C'.tensorScalarCoordinates D' n
    (z ⊗ₜ[ℚ] ((HomologicalComplex.tensorHom f g).f n).hom
      ((ιTensorObj C.complex D.complex ij.val.1 ij.val.2 n ij.property).hom (x ⊗ₜ[ℚ] y))) = _
  rw [CochainTensor.tensorHom_inclusion, TensorProduct.map_tmul]
  rw [tensorScalarCoordinates_generator, tensorScalarCoordinates_generator,
    CochainTensor.tensorHom_inclusion, TensorProduct.map_tmul]
  rfl

/-- Genuine complexification commutes with every actual total tensor chain map. -/
theorem tensorScalarCoordinates_naturality (f : C.complex ⟶ C'.complex)
    (g : D.complex ⟶ D'.complex) (n : ℤ) :
    (C'.tensorScalarCoordinates D' n).toLinearMap.comp
      (((HomologicalComplex.tensorHom f g).f n).hom.baseChange ℂ) =
      ((HomologicalComplex.tensorHom (actualScalarChainMap f) (actualScalarChainMap g)).f n).hom.comp
        (C.tensorScalarCoordinates D n).toLinearMap := by
  apply LinearMap.ext
  intro v
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z t =>
    obtain ⟨w,rfl⟩ := (CochainTensor.coordinates C.complex D.complex n).symm.surjective t
    induction w using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,hx,hy]
    | of ij t =>
      have hc : (CochainTensor.coordinates C.complex D.complex n).symm
          (DirectSum.of (fun ij : CochainTensor.DegreeIndex n =>
            (C.complex.X ij.val.1) ⊗[ℚ] (D.complex.X ij.val.2)) ij t) =
          (ιTensorObj C.complex D.complex ij.val.1 ij.val.2 n ij.property).hom t := by
        apply (CochainTensor.coordinates C.complex D.complex n).injective
        rw [LinearEquiv.apply_symm_apply,CochainTensor.coordinates_inclusion]
        rfl
      rw [hc]
      clear hc
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,hx,hy]
      | tmul x y => exact tensorScalarCoordinates_naturality_generator f g n ij z x y
end CodexAIGC.MixedHodge.FilteredRationalCochainComplex
