import CodexAIGCGenericCohomologyWeightRange
import CodexAIGCGenericWeightedScalarNumerators

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

 def scalarWeightSubcomplexTermEquiv (C : BoundedWeightedCochain K) (a i : ℤ) :
    ((scalarComplex C).weighted.weightSubcomplex a).X i ≃ₗ[ℂ]
      (ModuleCat.extendScalars (algebraMap K ℂ)).obj ((C.weighted.weightSubcomplex a).X i) :=
  (scalarGradedNumeratorEquiv C a i).trans
    (NativeScalarExtension.tensorEquiv (S:=ℂ) ((C.weighted.weightSubcomplex a).X i)).symm

def scalarWeightSubcomplexIso (C : BoundedWeightedCochain K) (a : ℤ) :
    (scalarComplex C).weighted.weightSubcomplex a ≅
    ((ModuleCat.extendScalars (algebraMap K ℂ)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (C.weighted.weightSubcomplex a) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (scalarWeightSubcomplexTermEquiv C a i).toModuleIso) (by
      intro i j hij
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      let ti := NativeScalarExtension.tensorEquiv (S:=ℂ) ((C.weighted.weightSubcomplex a).X i)
      let tj := NativeScalarExtension.tensorEquiv (S:=ℂ) ((C.weighted.weightSubcomplex a).X j)
      apply tj.injective
      have hi : ti (scalarWeightSubcomplexTermEquiv C a i x) = scalarGradedNumeratorEquiv C a i x :=
        ti.apply_symm_apply _
      have hj : tj (scalarWeightSubcomplexTermEquiv C a j
          (((scalarComplex C).weighted.weightSubcomplex a).d i j x)) =
          scalarGradedNumeratorEquiv C a j (((scalarComplex C).weighted.weightSubcomplex a).d i j x) :=
        tj.apply_symm_apply _
      have hn := NativeScalarExtension.tensorEquiv_naturality (S:=ℂ)
        ((C.weighted.weightSubcomplex a).d i j) (scalarWeightSubcomplexTermEquiv C a i x)
      rw [hi] at hn
      have hd := scalarGradedNumeratorEquiv_differential C a i j x
      exact hn.trans (hd.symm.trans hj.symm))

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarWeightSubcomplexIso_inclusion (C : BoundedWeightedCochain K) (a : ℤ) :
    (scalarWeightSubcomplexIso C a).hom ≫
      ((ModuleCat.extendScalars (algebraMap K ℂ)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (C.weighted.weightInclusion a).chainMap =
      ((scalarComplex C).weighted.weightInclusion a).chainMap := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (NativeScalarExtension.tensorEquiv (S:=ℂ) (C.weighted.complex.X i)).injective
  have hn := NativeScalarExtension.tensorEquiv_naturality (S:=ℂ)
    ((C.weighted.weightInclusion a).chainMap.f i) (scalarWeightSubcomplexTermEquiv C a i x)
  have hi : NativeScalarExtension.tensorEquiv (S:=ℂ) ((C.weighted.weightSubcomplex a).X i)
      (scalarWeightSubcomplexTermEquiv C a i x) = scalarGradedNumeratorEquiv C a i x :=
    LinearEquiv.apply_symm_apply _ _
  have he := congrArg (((C.weighted.weight i).step a).subtype.baseChange ℂ) hi
  exact hn.trans (he.trans (scalarGradedNumeratorEquiv_embedding C a i x))

end CodexAIGC.MixedHodge.BoundedWeightedCochain