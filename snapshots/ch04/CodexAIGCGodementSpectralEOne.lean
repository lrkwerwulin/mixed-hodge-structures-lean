import CodexAIGCNativeGodementSectionsNativeWeightGradedIso
import CodexAIGCNativeGodementHypercohomologyComputation
import CodexAIGCNativeSheafWeightedComparisonGrading
import CodexAIGCGenericSpectralSequence
import CodexAIGCPetersSteenbrinkCh04Foundations

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.GodementSpectralStepComparison
open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.NativeSheafFilteredComplexData MixedHodge.PetersSteenbrink.Ch04
variable {K : Type} [Field K] {X : TopCat}

def eOne (C : BoundedFiltered K X) (N : ℤ) [C.complex.IsStrictlyGE N] (a n : ℤ) :
    ModuleCat.of K ((C.godementSectionsWeightedWithBound N).weighted.SpectralPage 1 a n) ≅
      hypercohomology K X (weightedGradedPlus C a) n :=
  (C.godementSectionsWeightedWithBound N).weighted.eOneComplexHomologyIso a n ≪≫
    (homologyFunctor (ModuleCat K) (.up ℤ) n).mapIso (C.godementSectionsWeightGradedIso N a) ≪≫
    (nativeGodementHypercohomologyComputedIso K X (weightedGradedPlus C a) n).symm

end CodexAIGC.GodementSpectralStepComparison

#print axioms CodexAIGC.GodementSpectralStepComparison.eOne
