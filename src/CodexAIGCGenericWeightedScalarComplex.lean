import CodexAIGCGenericWeightedScalarNumerators

/-! Prepared and unverified: a genuine whole-complex GrW scalar
isomorphism, constructed from actual quotients and their differential square. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

def scalarGradedComplexIso (C : BoundedWeightedCochain K) (a : ℤ) :
    ((scalarComplex C).graded a).complex ≅
      ((ModuleCat.extendScalars (algebraMap K ℂ)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (C.graded a).complex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (scalarGradedTermEquiv C a i).toModuleIso) (by
      intro i j hij
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨v,rfl⟩ := (Submodule.mkQ_surjective
        (relativeSubspace (((scalarComplex C).weighted.weight i).step a)
          (((scalarComplex C).weighted.weight i).step (a-1)))) x
      let vi := scalarGradedNumeratorEquiv C a i v
      let w : ((scalarComplex C).weighted.weight j).step a :=
        ⟨((scalarComplex C).weighted.complex.d i j).hom v.val,
          (scalarComplex C).weighted.weight_preserves i j a ⟨v.val,v.property,rfl⟩⟩
      let di := NativeScalarExtension.tensorEquiv (S:=ℂ) ((C.graded a).complex.X i)
      let dj := NativeScalarExtension.tensorEquiv (S:=ℂ) ((C.graded a).complex.X j)
      apply dj.injective
      have hi : di (scalarGradedTermEquiv C a i (gradedClass _ _ v)) =
          FieldAmbientGraded.complexGradedProjection ((C.weighted.weight i).step a)
            ((C.weighted.weight i).step (a-1)) vi := by
        rw [scalarGradedTermEquiv_class]
        exact di.apply_symm_apply _
      have hj : dj (scalarGradedTermEquiv C a j
          ((scalarComplex C).weighted.gradedDifferential a i j (gradedClass _ _ v))) =
          FieldAmbientGraded.complexGradedProjection ((C.weighted.weight j).step a)
            ((C.weighted.weight j).step (a-1)) (scalarGradedNumeratorEquiv C a j w) := by
        rw [WeightedCochainComplex.gradedDifferential_class,scalarGradedTermEquiv_class]
        exact dj.apply_symm_apply _
      have hn := NativeScalarExtension.tensorEquiv_naturality (S:=ℂ)
        ((C.graded a).complex.d i j) (scalarGradedTermEquiv C a i (gradedClass _ _ v))
      rw [hi] at hn
      have hp := LinearMap.congr_fun
        (FieldAmbientGraded.complexGradedMap_naturality
          ((C.weighted.weight i).step a) ((C.weighted.weight i).step (a-1))
          ((C.weighted.weight j).step a) ((C.weighted.weight j).step (a-1))
          (C.weighted.complex.d i j).hom
          (fun y hy => C.weighted.weight_preserves i j a ⟨y,hy,rfl⟩)
          (fun y hy => C.weighted.weight_preserves i j (a-1) ⟨y,hy,rfl⟩)) vi
      have hv := scalarGradedNumeratorEquiv_differential C a i j v
      have hproj := congrArg (FieldAmbientGraded.complexGradedProjection
        ((C.weighted.weight j).step a) ((C.weighted.weight j).step (a-1))) hv.symm
      exact hn.trans (hp.trans (hproj.trans hj.symm)))

end CodexAIGC.MixedHodge.BoundedWeightedCochain
