import CodexAIGCNativeSheafGradedHodgeFiltration
import CodexAIGCNativeSingleFilteredGodementSteps
import CodexAIGCNativeGodementSectionsNativeGradedComparison

/-! Actual: the actual GrW of the full bifiltered ΓTotG
factory is isomorphic, including every actual F step, to the actual
single-filtered ΓTotG of the original sheaf GrW. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory NativeModuleSheaves
variable {X : TopCat}

def BoundedBifiltered.godementSectionsGradedSingleIso
    (C : BoundedBifiltered ℂ X) (N a : ℤ) [C.complex.IsStrictlyGE N] :
    ((C.godementSectionsNativeWithBound N).nativeGraded a).complex ≅
      (C.gradedSingleFilteredSheafComplex a).godementNative.complex :=
  C.godementSectionsNativeGradedIso N a

lemma BoundedBifiltered.godementSectionsGradedSingleIso_hodge
    (C : BoundedBifiltered ℂ X) (N a p i : ℤ) [C.complex.IsStrictlyGE N] :
    ((((C.godementSectionsNativeWithBound N).nativeGraded a).filtration i).step p).map
        ((C.godementSectionsGradedSingleIso N a).hom.f i).hom =
      ((C.gradedSingleFilteredSheafComplex a).godementNative.filtration i).step p := by
  rw [SingleFilteredSheafComplex.godementNative_hodge_step]
  exact C.godementSectionsNativeGradedIso_hodge N a p i

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
