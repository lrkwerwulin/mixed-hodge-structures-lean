import CodexAIGCGenericEquivSquareRange
import CodexAIGCNativeScalarExtensionTensor
import CodexAIGCFieldComplexification

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.NativeScalarExtension
open CategoryTheory
variable {K : Type} [Field K] [Algebra K ℂ]

theorem range_map_tensorEquiv {M N : ModuleCat K} (f : M ⟶ N) :
    (LinearMap.range ((ModuleCat.extendScalars (algebraMap K ℂ)).map f).hom).map
      (tensorEquiv (S:=ℂ) N).toLinearMap = (LinearMap.range f.hom).baseChange ℂ := by
  have hs : (tensorEquiv (S:=ℂ) N).toLinearMap.comp
      ((ModuleCat.extendScalars (algebraMap K ℂ)).map f).hom =
      (f.hom.baseChange ℂ).comp (tensorEquiv (S:=ℂ) M).toLinearMap := by
    apply LinearMap.ext
    intro x
    exact tensorEquiv_naturality f x
  have he := range_map_of_equiv_square (tensorEquiv (S:=ℂ) M)
    (tensorEquiv (S:=ℂ) N) ((ModuleCat.extendScalars (algebraMap K ℂ)).map f).hom
    (f.hom.baseChange ℂ) hs
  have hr : (LinearMap.range f.hom).baseChange ℂ = LinearMap.range (f.hom.baseChange ℂ) := by
    simpa only [Submodule.map_top, Submodule.baseChange_top] using
      (FieldComplexification.baseChange_map f.hom (⊤ : Submodule K M))
  exact he.trans hr.symm

theorem range_nativeScalar_eq_comap {M N : ModuleCat K} (f : M ⟶ N) :
    LinearMap.range ((ModuleCat.extendScalars (algebraMap K ℂ)).map f).hom =
      ((LinearMap.range f.hom).baseChange ℂ).comap (tensorEquiv (S:=ℂ) N).toLinearMap := by
  rw [← range_map_tensorEquiv f]
  exact (Submodule.comap_map_eq_of_injective (tensorEquiv (S:=ℂ) N).injective _).symm

end CodexAIGC.MixedHodge.NativeScalarExtension