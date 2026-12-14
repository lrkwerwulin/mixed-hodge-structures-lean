import CodexAIGCGenericWeightedScalarFunctor
import CodexAIGCGenericWeightedScalarComplex

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  {C D : BoundedWeightedCochain K}

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarGradedNumeratorEquiv_map (g : C ⟶ D) (a i : ℤ)
    (x : ((scalarComplex C).weighted.weight i).step a) :
    scalarGradedNumeratorEquiv D a i
      ⟨((scalarWeightedMap g).chainMap.f i).hom x.val,
        (scalarWeightedMap g).weight_preserves i a ⟨x.val,x.property,rfl⟩⟩ =
      ((numeratorMap ((C.weighted.weight i).step a) ((D.weighted.weight i).step a)
        (g.chainMap.f i).hom (fun v hv => g.weight_preserves i a ⟨v,hv,rfl⟩)).baseChange ℂ)
        (scalarGradedNumeratorEquiv C a i x) := by
  have hinj : Function.Injective (((D.weighted.weight i).step a).subtype.baseChange ℂ) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  apply hinj
  have hn := LinearMap.congr_fun
    (FieldAmbientGraded.complexNumeratorMap_naturality
      ((C.weighted.weight i).step a) ((D.weighted.weight i).step a)
      (g.chainMap.f i).hom (fun v hv => g.weight_preserves i a ⟨v,hv,rfl⟩))
    (scalarGradedNumeratorEquiv C a i x)
  change (((D.weighted.weight i).step a).subtype.baseChange ℂ) _ =
    ((g.chainMap.f i).hom.baseChange ℂ)
      ((((C.weighted.weight i).step a).subtype.baseChange ℂ) _) at hn
  have hd := NativeScalarExtension.tensorEquiv_naturality (S:=ℂ) (g.chainMap.f i) x.val
  exact (scalarGradedNumeratorEquiv_embedding D a i _).trans
    (hd.trans (hn.trans (congrArg ((g.chainMap.f i).hom.baseChange ℂ)
      (scalarGradedNumeratorEquiv_embedding C a i x))).symm)

end CodexAIGC.MixedHodge.BoundedWeightedCochain