import CodexAIGCNativeCanonicalGodementWeightedRestriction
import CodexAIGCNativeGodementWeightedComparisonMap
import CodexAIGCComparisonAppendArrow

/-! Prepared, unverified: complete weighted source-linear kappa transport
through Godement sections. The actual restriction endpoint is appended as
a genuine filtered isomorphism; no endpoint W square or augmented-QI
conclusion is an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S] {X : TopCat} (f : K →+* S)

def BoundedFiltered.godementWeightedRestrictionIso (C : BoundedFiltered S X) :
    BoundedWeightedCochain.restrict f C.godementSectionsWeighted ≅
      (C.restrictCoefficients f).godementSectionsWeighted :=
  (BoundedWeightedCochain.restrictFunctor f).mapIso C.canonicalGodementWeightedIso.symm ≪≫
    C.canonicalGodementRestrictionIso f ≪≫
    (C.restrictCoefficients f).canonicalGodementWeightedIso

lemma godementWeightedRestrictionIso_filteredQuasiIso (C : BoundedFiltered S X) :
    BoundedWeightedCochain.filteredQuasiIso
      (C.godementWeightedRestrictionIso f).inv := by
  intro a
  let e := (BoundedCochain.forget (ModuleCat K)).mapIso
    ((BoundedWeightedCochain.gradedFunctor a).mapIso (C.godementWeightedRestrictionIso f))
  exact inferInstanceAs (QuasiIso e.inv)

def SourceLinearWeightedSheafComparison.godementWeightedSections
    {C : BoundedFiltered K X} {D : BoundedFiltered S X}
    (p : SourceLinearWeightedSheafComparison f C D) :
    PseudoMorphism (fun {_ _} g => BoundedWeightedCochain.filteredQuasiIso g)
      C.godementSectionsWeighted
      (BoundedWeightedCochain.restrict f D.godementSectionsWeighted) :=
  p.godementWeightedMap.postcompose (D.godementWeightedRestrictionIso f).inv
    (godementWeightedRestrictionIso_filteredQuasiIso f D)

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
