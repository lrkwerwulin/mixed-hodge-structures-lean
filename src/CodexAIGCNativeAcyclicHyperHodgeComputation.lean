import CodexAIGCNativeAcyclicHypercohomologyImages
import CodexAIGCNativeSheafHypercohomologyFiltration

/-! Prepared, unverified: when the actual ambient and filtered complexes
have Γ-acyclic terms, B.18 identifies native hyper-Hodge images with the
images of actual sections-complex cohomology. These are genuine R^nΓ
vanishing assumptions on terms, not an assumed filtration square. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory CategoryTheory.Limits HomologicalComplex
variable {X : TopCat}

lemma hypercohomologyHodgeStep_acyclic_computation
    (C : CochainComplex.Plus (NativeModuleSheaves.ModuleSheaf ℂ X))
    (F : Decreasing ℂ X C.obj) (n p : ℤ)
    (hC : ∀ i, NativeModuleSheaves.NativeGlobalSectionsAcyclic ℂ X (C.obj.X i))
    (hF : ∀ i, NativeModuleSheaves.NativeGlobalSectionsAcyclic ℂ X
      ((boundedHodgeStep C F p).obj.X i)) :
    (hypercohomologyHodgeStep C F n p).map
        (NativeModuleSheaves.nativeAcyclicHypercohomologyComputedIso ℂ X C hC n).hom.hom =
      LinearMap.range (homologyMap
        (((NativeModuleSheaves.nativeGlobalSections ℂ X).mapHomologicalComplex (.up ℤ)).map
          (hodgeInclusion C F p).hom) n).hom :=
  NativeModuleSheaves.nativeAcyclicHypercohomology_range_map ℂ X
    (hodgeInclusion C F p) hF hC n

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
