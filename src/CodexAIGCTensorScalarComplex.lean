import CodexAIGCTensorScalarCoordinates
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open CategoryTheory HomologicalComplex Complexification
open scoped TensorProduct DirectSum
namespace FilteredRationalCochainComplex

theorem scalarTensor_units_smul {V : Type*} [AddCommGroup V] [Module ℚ V]
    (z : ℂ) (c : ℤˣ) (v : V) : z ⊗ₜ[ℚ] (c • v)=c • (z ⊗ₜ[ℚ] v) := by
  simp [Units.smul_def]

/-- The scalar total comparison commutes with the actual differential on generators. -/
theorem tensorScalarCoordinates_d_generator (C D : FilteredRationalCochainComplex.{0})
    (n : ℤ) (ij : CochainTensor.DegreeIndex n) (z : ℂ)
    (x : C.complex.X ij.val.1) (y : D.complex.X ij.val.2) :
    C.tensorScalarCoordinates D (n+1)
      (((CochainTensor.complex C.complex D.complex).d n (n+1)).hom.baseChange ℂ
        (z ⊗ₜ[ℚ] (HomologicalComplex.ιTensorObj C.complex D.complex ij.val.1 ij.val.2 n ij.property).hom
          (x ⊗ₜ[ℚ] y))) =
      ((CochainTensor.complex C.complexifiedComplex D.complexifiedComplex).d n (n+1)).hom
        (C.tensorScalarCoordinates D n
          (z ⊗ₜ[ℚ] (HomologicalComplex.ιTensorObj C.complex D.complex ij.val.1 ij.val.2 n ij.property).hom
            (x ⊗ₜ[ℚ] y))) := by
  change C.tensorScalarCoordinates D (n+1)
    (z ⊗ₜ[ℚ] ((CochainTensor.complex C.complex D.complex).d n (n+1)).hom
      ((HomologicalComplex.ιTensorObj C.complex D.complex ij.val.1 ij.val.2 n ij.property).hom
        (x ⊗ₜ[ℚ] y))) = _
  rw [CochainTensor.inclusion_d_tmul,TensorProduct.tmul_add,scalarTensor_units_smul,map_add]
  rw [tensorScalarCoordinates_generator]
  rw [CochainTensor.inclusion_d_tmul]
  have hleft := C.tensorScalarCoordinates_generator D (n+1)
    ⟨(ij.val.1+1,ij.val.2),by have := ij.property; omega⟩ z
    ((C.complex.d ij.val.1 (ij.val.1+1)).hom x) y
  have hright := C.tensorScalarCoordinates_generator D (n+1)
    ⟨(ij.val.1,ij.val.2+1),by have := ij.property; omega⟩ z x
    ((D.complex.d ij.val.2 (ij.val.2+1)).hom y)
  have hs (v : Carrier ((CochainTensor.complex C.complex D.complex).X (n+1))) :
      C.tensorScalarCoordinates D (n+1) (ij.val.1.negOnePow • v)=
        ij.val.1.negOnePow • C.tensorScalarCoordinates D (n+1) v := by
    change C.tensorScalarCoordinates D (n+1) ((ij.val.1.negOnePow : ℤ) • v)=
      (ij.val.1.negOnePow : ℤ) • C.tensorScalarCoordinates D (n+1) v
    exact map_zsmul (C.tensorScalarCoordinates D (n+1)) (ij.val.1.negOnePow : ℤ) v
  rw [hs]
  simpa only [complexifiedComplex] using! congrArg₂ (· + ·) hleft
    (congrArg (fun v => ij.val.1.negOnePow • v) hright)
/-- Naturality with the genuine total differential, on all vectors. -/
theorem tensorScalarCoordinates_d (C D : FilteredRationalCochainComplex.{0}) (n : ℤ) :
    (C.tensorScalarCoordinates D (n+1)).toLinearMap.comp
      (((CochainTensor.complex C.complex D.complex).d n (n+1)).hom.baseChange ℂ)=
    ((CochainTensor.complex C.complexifiedComplex D.complexifiedComplex).d n (n+1)).hom.comp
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
            (C.complex.X ij.val.1) ⊗[ℚ] (D.complex.X ij.val.2)) ij t)=
          (HomologicalComplex.ιTensorObj C.complex D.complex ij.val.1 ij.val.2 n ij.property).hom t := by
        apply (CochainTensor.coordinates C.complex D.complex n).injective
        rw [LinearEquiv.apply_symm_apply,CochainTensor.coordinates_inclusion]
        rfl
      rw [hc]
      clear hc
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,hx,hy]
      | tmul x y => exact C.tensorScalarCoordinates_d_generator D n ij z x y

/-- Actual degreewise complexification of the rational total tensor. -/
def tensorComplexifiedComplex (C D : FilteredRationalCochainComplex.{0}) :
    CochainComplex (ModuleCat.{0} ℂ) ℤ where
  X i := ModuleCat.of ℂ (Carrier ((CochainTensor.complex C.complex D.complex).X i))
  d i j := ModuleCat.ofHom (((CochainTensor.complex C.complex D.complex).d i j).hom.baseChange ℂ)
  shape i j hij := by
    apply ModuleCat.hom_ext
    rw [(CochainTensor.complex C.complex D.complex).shape i j hij]
    exact LinearMap.baseChange_zero
  d_comp_d' i j k hij hjk := by
    apply ModuleCat.hom_ext
    change (((CochainTensor.complex C.complex D.complex).d j k).hom.baseChange ℂ).comp
      (((CochainTensor.complex C.complex D.complex).d i j).hom.baseChange ℂ)=0
    rw [← LinearMap.baseChange_comp]
    have h : ((CochainTensor.complex C.complex D.complex).d j k).hom.comp
        ((CochainTensor.complex C.complex D.complex).d i j).hom=0 :=
      congrArg (fun f => f.hom) ((CochainTensor.complex C.complex D.complex).d_comp_d i j k)
    rw [h,LinearMap.baseChange_zero]

/-- Genuine scalar-extension tensor comparison as an isomorphism of actual cochain complexes. -/
def tensorScalarComplexIso (C D : FilteredRationalCochainComplex.{0}) :
    C.tensorComplexifiedComplex D ≅ CochainTensor.complex C.complexifiedComplex D.complexifiedComplex :=
  HomologicalComplex.Hom.isoOfComponents (fun i => (C.tensorScalarCoordinates D i).toModuleIso)
    (by
      intro i j hij
      obtain rfl : j=i+1 := by change i+1=j at hij; omega
      apply ModuleCat.hom_ext
      exact (C.tensorScalarCoordinates_d D i).symm)

end FilteredRationalCochainComplex
end CodexAIGC.MixedHodge




