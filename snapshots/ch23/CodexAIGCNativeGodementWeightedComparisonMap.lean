import CodexAIGCNativeGodementWeightedFrontendComparison
import CodexAIGCComparisonMappedRealization

/-! Actual: functorial transport of the complete raw
weighted kappa diagram through actual Godement sections. Every backwards
arrow remains filtered-QI by the proved graded comparison; no realization
or final comparison isomorphism is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory Comparison
variable {K : Type} [Field K] {X : TopCat}

abbrev GodementWeightedComparison (C D : BoundedWeightedCochain K) :=
  PseudoMorphism (fun {_ _} g => BoundedWeightedCochain.filteredQuasiIso g) C D

def _root_.CodexAIGC.MixedHodge.Comparison.PseudoMorphism.godementWeightedMap {C D : BoundedFiltered K X}
    (p : PseudoMorphism (fun {_ _} g => FilteredQuasiIso K X g) C D) :
    GodementWeightedComparison C.godementSectionsWeighted D.godementSectionsWeighted :=
  p.map godementSectionsWeightedFunctor
    (fun g hg => godementSectionsWeightedFunctor_filteredQuasiIso g hg)

lemma _root_.CodexAIGC.MixedHodge.Comparison.PseudoMorphism.godementWeightedMap_realize
    {E : Type*} [Category E]
    (F : BoundedWeightedCochain K ⥤ E)
    (hF : BoundedWeightedCochain.filteredQuasiIso.IsInvertedBy F)
    (hGF : (show MorphismProperty (BoundedFiltered K X) from
      fun {_ _} g => FilteredQuasiIso K X g).IsInvertedBy
      (godementSectionsWeightedFunctor ⋙ F))
    {C D : BoundedFiltered K X}
    (p : PseudoMorphism (fun {_ _} g => FilteredQuasiIso K X g) C D) :
    p.godementWeightedMap.realize F hF =
      p.realize (godementSectionsWeightedFunctor ⋙ F) hGF :=
  p.realize_map godementSectionsWeightedFunctor
    (fun g hg => godementSectionsWeightedFunctor_filteredQuasiIso g hg) F hF hGF

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
