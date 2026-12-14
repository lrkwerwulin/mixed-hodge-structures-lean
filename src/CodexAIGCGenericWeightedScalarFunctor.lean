import CodexAIGCGenericWeightedScalarExtension

/-! Prepared and unverified: native complex scalar extension is an actual
functor on bounded weighted complexes, with the genuine extended weights. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

def scalarWeightedMap {C D : BoundedWeightedCochain K} (g : C ⟶ D) :
    scalarComplex C ⟶ scalarComplex D where
  chainMap := ((ModuleCat.extendScalars (algebraMap K ℂ)).mapHomologicalComplex
    (ComplexShape.up ℤ)).map g.chainMap
  weight_preserves := by
    intro i a
    rintro x ⟨y,hy,rfl⟩
    change NativeScalarExtension.tensorEquiv (S:=ℂ) (D.weighted.complex.X i)
      (((ModuleCat.extendScalars (algebraMap K ℂ)).map (g.chainMap.f i)).hom y) ∈
        ((D.weighted.weight i).step a).baseChange ℂ
    rw [NativeScalarExtension.tensorEquiv_naturality]
    have hle : (((C.weighted.weight i).step a).baseChange ℂ).map
        ((g.chainMap.f i).hom.baseChange ℂ) ≤ ((D.weighted.weight i).step a).baseChange ℂ := by
      rw [← FieldComplexification.baseChange_map]
      exact Submodule.baseChange_mono ℂ (g.weight_preserves i a)
    exact hle ⟨_,hy,rfl⟩

def scalarWeightedFunctor : BoundedWeightedCochain K ⥤ BoundedWeightedCochain ℂ where
  obj C := scalarComplex C
  map g := scalarWeightedMap g
  map_id C := by
    apply WeightedCochainComplex.Map.ext
    exact ((ModuleCat.extendScalars (algebraMap K ℂ)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map_id C.weighted.complex
  map_comp g h := by
    apply WeightedCochainComplex.Map.ext
    exact ((ModuleCat.extendScalars (algebraMap K ℂ)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map_comp g.chainMap h.chainMap

end CodexAIGC.MixedHodge.BoundedWeightedCochain
