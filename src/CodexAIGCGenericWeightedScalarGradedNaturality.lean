import CodexAIGCGenericWeightedScalarNumeratorMaps

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  {C D : BoundedWeightedCochain K}

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarGradedComplexIso_naturality (g : C ⟶ D) (a : ℤ) :
    (scalarWeightedMap g).weightGradedMap a ≫ (scalarGradedComplexIso D a).hom =
      (scalarGradedComplexIso C a).hom ≫
        ((ModuleCat.extendScalars (algebraMap K ℂ)).mapHomologicalComplex
          (ComplexShape.up ℤ)).map (g.weightGradedMap a) := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace (((scalarComplex C).weighted.weight i).step a)
    (((scalarComplex C).weighted.weight i).step (a-1))).mkQ_surjective x
  let vi := scalarGradedNumeratorEquiv C a i v
  let w : ((scalarComplex D).weighted.weight i).step a :=
    ⟨((scalarWeightedMap g).chainMap.f i).hom v.val,
      (scalarWeightedMap g).weight_preserves i a ⟨v.val,v.property,rfl⟩⟩
  let di := NativeScalarExtension.tensorEquiv (S:=ℂ) ((C.graded a).complex.X i)
  let dj := NativeScalarExtension.tensorEquiv (S:=ℂ) ((D.graded a).complex.X i)
  apply dj.injective
  have hi : di (scalarGradedTermEquiv C a i (gradedClass _ _ v)) =
      FieldAmbientGraded.complexGradedProjection ((C.weighted.weight i).step a)
        ((C.weighted.weight i).step (a-1)) vi := by
    rw [scalarGradedTermEquiv_class]
    exact di.apply_symm_apply _
  have hj : dj (scalarGradedTermEquiv D a i
      (((scalarWeightedMap g).weightGradedMap a).f i |>.hom (gradedClass _ _ v))) =
      FieldAmbientGraded.complexGradedProjection ((D.weighted.weight i).step a)
        ((D.weighted.weight i).step (a-1)) (scalarGradedNumeratorEquiv D a i w) := by
    change dj (scalarGradedTermEquiv D a i (gradedClass _ _ w)) = _
    rw [scalarGradedTermEquiv_class]
    exact dj.apply_symm_apply _
  have hn := NativeScalarExtension.tensorEquiv_naturality (S:=ℂ)
    ((g.weightGradedMap a).f i) (scalarGradedTermEquiv C a i (gradedClass _ _ v))
  change dj _ = ((g.weightGradedMap a).f i).hom.baseChange ℂ
    (di (scalarGradedTermEquiv C a i (gradedClass _ _ v))) at hn
  rw [hi] at hn
  have hp := LinearMap.congr_fun
    (FieldAmbientGraded.complexGradedMap_naturality
      ((C.weighted.weight i).step a) ((C.weighted.weight i).step (a-1))
      ((D.weighted.weight i).step a) ((D.weighted.weight i).step (a-1))
      (g.chainMap.f i).hom
      (fun y hy => g.weight_preserves i a ⟨y,hy,rfl⟩)
      (fun y hy => g.weight_preserves i (a-1) ⟨y,hy,rfl⟩)) vi
  have hv := scalarGradedNumeratorEquiv_map g a i v
  have hproj := congrArg (FieldAmbientGraded.complexGradedProjection
    ((D.weighted.weight i).step a) ((D.weighted.weight i).step (a-1))) hv.symm
  exact (hn.trans (hp.trans (hproj.trans hj.symm))).symm

end CodexAIGC.MixedHodge.BoundedWeightedCochain