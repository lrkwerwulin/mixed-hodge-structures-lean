import CodexAIGCNativeSheafGradedGodementFilteredIso
import CodexAIGCFilteredEquivalenceStrictness

/-! Actual: actual differential strictness of the full native
Godement GrW model follows from the defining strictness of the original
GrW single-filtered Godement model, using the proved F-step dictionary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory
variable {X : TopCat}

 theorem BoundedBifiltered.godementSectionsNativeGraded_differentialStrict
    (C : BoundedBifiltered ℂ X) (N a : ℤ) [C.complex.IsStrictlyGE N]
    (h : (C.gradedSingleFilteredSheafComplex a).godementNative.DifferentialStrict) :
    ((C.godementSectionsNativeWithBound N).nativeGraded a).DifferentialStrict := by
  intro n p
  let e := C.godementSectionsGradedSingleIso N a
  apply FilteredEquivalenceTransport.strict_of_equiv
    (((C.godementSectionsNativeWithBound N).nativeGraded a).complex.d n (n+1)).hom
    ((C.gradedSingleFilteredSheafComplex a).godementNative.complex.d n (n+1)).hom
    (HomologicalComplex.Hom.isoApp e n).toLinearEquiv
    (HomologicalComplex.Hom.isoApp e (n+1)).toLinearEquiv
    (((C.godementSectionsNativeWithBound N).nativeGraded a).filtration n |>.step p)
    (((C.godementSectionsNativeWithBound N).nativeGraded a).filtration (n+1) |>.step p)
    ((C.gradedSingleFilteredSheafComplex a).godementNative.filtration n |>.step p)
    ((C.gradedSingleFilteredSheafComplex a).godementNative.filtration (n+1) |>.step p)
    (C.godementSectionsGradedSingleIso_hodge N a p n)
    (C.godementSectionsGradedSingleIso_hodge N a p (n+1))
  · intro x
    have hs := congrArg (fun f => f.hom x) (e.hom.comm n (n+1))
    exact hs.symm
  · exact h n p

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData