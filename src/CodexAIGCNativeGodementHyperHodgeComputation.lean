import CodexAIGCNativeGodementHypercohomologyImages
import CodexAIGCNativeSheafHypercohomologyFiltration

/-! Prepared, unverified. Actual hyper-Hodge images are computed by the
Godement total resolution of the actual filtered inclusion. No acyclicity
of the original terms and no assumed filtration square are required. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory CategoryTheory.Limits HomologicalComplex
variable {X : TopCat}

lemma hypercohomologyHodgeStep_godement_computation
    (C : CochainComplex.Plus (NativeModuleSheaves.ModuleSheaf ℂ X))
    (F : Decreasing ℂ X C.obj) (n p : ℤ) :
    (hypercohomologyHodgeStep C F n p).map
        (NativeModuleSheaves.nativeGodementHypercohomologyComputedIso ℂ X C n).hom.hom =
      LinearMap.range (homologyMap
        (((NativeModuleSheaves.nativeGlobalSections ℂ X).mapHomologicalComplex (.up ℤ)).map
          ((NativeModuleSheaves.nativeBoundedGodementTotalFunctor ℂ X).map
            (hodgeInclusion C F p)).hom) n).hom :=
  NativeModuleSheaves.nativeGodementHypercohomology_range_map ℂ X
    (hodgeInclusion C F p) n

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData