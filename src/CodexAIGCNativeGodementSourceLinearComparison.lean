import CodexAIGCNativeRestrictionGodementSectionsWeight
import CodexAIGCNativeGodementSectionsBoundedFunctor
import CodexAIGCNativeSheafComparisonHypercohomologyMate
import CodexAIGCSourceLinearCoefficientComparisons
import CodexAIGCComparisonMappedRealization
import CodexAIGCComparisonAppendArrow

/-! Actual: all vertices and arrows of a raw source-linear
sheaf comparison are transported to actual Godement sections. The final
restriction comparison is the proved whole chain isomorphism, not an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory NativeModuleSheaves Comparison
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def godementSectionsRestrictionBoundedIso
    (D : CochainComplex.Plus (ModuleSheaf S X)) :
    (nativeGodementSectionsBoundedFunctor R X).obj (restrictPlus X f D) ≅
      (restrictBoundedCochain f).obj
        ((nativeGodementSectionsBoundedFunctor S X).obj D) where
  hom := ((restrictGodementSectionsNatIso X f).app D.obj).inv
  inv := ((restrictGodementSectionsNatIso X f).app D.obj).hom
  hom_inv_id := ((restrictGodementSectionsNatIso X f).app D.obj).inv_hom_id
  inv_hom_id := ((restrictGodementSectionsNatIso X f).app D.obj).hom_inv_id

def SourceLinearSheafComparison.godementSections
    {C : CochainComplex.Plus (ModuleSheaf R X)}
    {D : CochainComplex.Plus (ModuleSheaf S X)}
    (p : SourceLinearSheafComparison X f C D) :
    SourceLinearCoefficientPseudoMorphism f
      ((nativeGodementSectionsBoundedFunctor R X).obj C)
      ((nativeGodementSectionsBoundedFunctor S X).obj D) :=
  (p.map (nativeGodementSectionsBoundedFunctor R X)
    (nativeGodementSectionsBoundedFunctor_quasiIso R X)).postcompose
      (godementSectionsRestrictionBoundedIso X f D).hom (by
        exact inferInstanceAs
          (QuasiIso ((restrictGodementSectionsNatIso X f).app D.obj).inv))

end CodexAIGC.MixedHodge.NativeSheafCoefficients