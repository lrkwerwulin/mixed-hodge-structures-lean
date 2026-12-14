import CodexAIGCGenericScalarCohomologyNaturality

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarCohomologyNumeratorEquiv_naturality {C D : BoundedWeightedCochain K}
    (g : C ⟶ D) (a n : ℤ) (x : ((scalarComplex C).weighted.cohomologyWeight n).step a) :
    scalarCohomologyNumeratorEquiv D a n
      ⟨(scalarWeightedMap g).cohomologyLinear n x.val,
        (scalarWeightedMap g).cohomologyLinear_preserves_weight n a ⟨x.val,x.property,rfl⟩⟩ =
    ((numeratorMap ((C.weighted.cohomologyWeight n).step a) ((D.weighted.cohomologyWeight n).step a)
      (g.cohomologyLinear n)
      (fun v hv => g.cohomologyLinear_preserves_weight n a ⟨v,hv,rfl⟩)).baseChange ℂ)
      (scalarCohomologyNumeratorEquiv C a n x) := by
  have hinj : Function.Injective (((D.weighted.cohomologyWeight n).step a).subtype.baseChange ℂ) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  apply hinj
  have hn := LinearMap.congr_fun (FieldAmbientGraded.complexNumeratorMap_naturality
    ((C.weighted.cohomologyWeight n).step a) ((D.weighted.cohomologyWeight n).step a)
    (g.cohomologyLinear n)
    (fun v hv => g.cohomologyLinear_preserves_weight n a ⟨v,hv,rfl⟩))
    (scalarCohomologyNumeratorEquiv C a n x)
  have ht := scalarCohomologyTensorEquiv_naturality g n x.val
  exact (scalarCohomologyNumeratorEquiv_embedding D a n _).trans
    (ht.trans (hn.trans (congrArg ((g.cohomologyLinear n).baseChange ℂ)
      (scalarCohomologyNumeratorEquiv_embedding C a n x))).symm)

end CodexAIGC.MixedHodge.BoundedWeightedCochain