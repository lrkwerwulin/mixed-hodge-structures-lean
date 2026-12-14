import CodexAIGCGenericWeightedScalarGraded
import CodexAIGCFieldAmbientGradedNaturality

/-! Prepared and unverified: the true scalar-extension numerator
dictionary and its differential square, with no filtration hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarGradedNumeratorEquiv_embedding (C : BoundedWeightedCochain K)
    (a i : ℤ) (x : ((scalarComplex C).weighted.weight i).step a) :
    (((C.weighted.weight i).step a).subtype.baseChange ℂ)
      (scalarGradedNumeratorEquiv C a i x) =
        NativeScalarExtension.tensorEquiv (S:=ℂ) (C.weighted.complex.X i) x.val := by
  let t := Submodule.toBaseChange.toLinearEquiv ℂ ((C.weighted.weight i).step a)
  have h := congrArg Subtype.val (t.apply_symm_apply
    ((NativeScalarExtension.tensorEquiv (S:=ℂ) (C.weighted.complex.X i)).ofSubmodule'
      (((C.weighted.weight i).step a).baseChange ℂ) x))
  exact h

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarGradedNumeratorEquiv_differential (C : BoundedWeightedCochain K)
    (a i j : ℤ) (x : ((scalarComplex C).weighted.weight i).step a) :
    scalarGradedNumeratorEquiv C a j
      ⟨((scalarComplex C).weighted.complex.d i j).hom x.val,
        (scalarComplex C).weighted.weight_preserves i j a ⟨x.val,x.property,rfl⟩⟩ =
    ((numeratorMap ((C.weighted.weight i).step a) ((C.weighted.weight j).step a)
      (C.weighted.complex.d i j).hom
      (fun v hv => C.weighted.weight_preserves i j a ⟨v,hv,rfl⟩)).baseChange ℂ)
        (scalarGradedNumeratorEquiv C a i x) := by
  have hinj : Function.Injective (((C.weighted.weight j).step a).subtype.baseChange ℂ) := Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  apply hinj
  have hn := LinearMap.congr_fun
    (FieldAmbientGraded.complexNumeratorMap_naturality
      ((C.weighted.weight i).step a) ((C.weighted.weight j).step a)
      (C.weighted.complex.d i j).hom
      (fun v hv => C.weighted.weight_preserves i j a ⟨v,hv,rfl⟩))
    (scalarGradedNumeratorEquiv C a i x)
  have hd := NativeScalarExtension.tensorEquiv_naturality (S:=ℂ)
    (C.weighted.complex.d i j) x.val
  change (((C.weighted.weight j).step a).subtype.baseChange ℂ) _ = ((C.weighted.complex.d i j).hom.baseChange ℂ) ((((C.weighted.weight i).step a).subtype.baseChange ℂ) _) at hn
  exact (scalarGradedNumeratorEquiv_embedding C a j _).trans (hd.trans (hn.trans (congrArg ((C.weighted.complex.d i j).hom.baseChange ℂ) (scalarGradedNumeratorEquiv_embedding C a i x))).symm)

end CodexAIGC.MixedHodge.BoundedWeightedCochain
