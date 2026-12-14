import CodexAIGCNativeSectionsModuleFiltrations
import CodexAIGCNativeCanonicalGodementFilteredAugmentation
import CodexAIGCNativeGodementBifilteredModel

/-! The genuine global-section complex of a Godement total resolution
with the actual W/F ranges and degree-dependent finite bounds. These are
the existing native module-complex inputs, without termwise finiteness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits CochainComplex
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
variable {K : Type} [Field K] {X : TopCat}

def BoundedFiltered.godementSectionsWeightedWithBound
    (C : BoundedFiltered K X) (N : ℤ) [C.complex.IsStrictlyGE N] :
    BoundedWeightedCochain K :=
  (C.godementTotalWithBound N).moduleSectionsWeighted

def BoundedFiltered.godementSectionsWeighted (C : BoundedFiltered K X) :
    BoundedWeightedCochain K := by
  classical
  let N := Classical.choose C.boundedBelow
  letI := Classical.choose_spec C.boundedBelow
  exact C.godementSectionsWeightedWithBound N

def BoundedBifiltered.godementSectionsBifilteredWithBound
    (C : BoundedBifiltered K X) (N : ℤ) [C.complex.IsStrictlyGE N] :
    BifilteredCochainComplex K :=
  (C.godementTotalWithBound N).moduleSectionsBifiltered

def BoundedBifiltered.godementSectionsNativeWithBound
    (C : BoundedBifiltered ℂ X) (N : ℤ) [C.complex.IsStrictlyGE N] :
    BoundedNativeBifilteredCochain :=
  (C.godementTotalWithBound N).moduleSectionsNativeBifiltered

def BoundedBifiltered.godementSectionsNative (C : BoundedBifiltered ℂ X) :
    BoundedNativeBifilteredCochain := by
  classical
  let N := Classical.choose C.boundedBelow
  letI := Classical.choose_spec C.boundedBelow
  exact C.godementSectionsNativeWithBound N

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
