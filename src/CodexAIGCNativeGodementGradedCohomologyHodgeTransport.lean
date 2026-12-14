import CodexAIGCNativeGodementSectionsNativeGradedComparison
import CodexAIGCCochainCohomologySubspaces

/-! Prepared, unverified: the genuine cohomology isomorphism transports
native induced F to the actual cycle/projection image on ΓTotG GrW.
Neither differential strictness nor a scalar comparison is an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open NativeModuleSheaves ModuleSubcomplexFiltrations
variable {X : TopCat}

def BoundedBifiltered.godementSectionsNativeGradedCohomologyIso
    (C : BoundedBifiltered ℂ X) (N a n : ℤ) [C.complex.IsStrictlyGE N] :
    ((C.godementSectionsNativeWithBound N).nativeGraded a).complex.homology n ≅
      ((nativeGodementSectionsComplexFunctor ℂ X).obj (C.weight.graded a)).homology n :=
  (homologyFunctor (ModuleCat ℂ) (.up ℤ) n).mapIso
    (C.godementSectionsNativeGradedIso N a)

lemma BoundedBifiltered.godementSectionsNativeGradedCohomologyIso_hodge
    (C : BoundedBifiltered ℂ X) (N a n p : ℤ) [C.complex.IsStrictlyGE N] :
    ((((C.godementSectionsNativeWithBound N).nativeGraded a).cohomologyFiltration n).step p).map
      (C.godementSectionsNativeGradedCohomologyIso N a n).hom.hom =
    CochainCohomologySubspaces.inducedSubspace
      ((nativeGodementSectionsComplexFunctor ℂ X).obj (C.weight.graded a)) n
      (termRange (ExactFunctorFiltrations.mappedSubobject
        (nativeGodementSectionsComplexFunctor ℂ X) (C.gradedHodgeStep a p)) n) := by
  exact CochainCohomologySubspaces.iso_inducedSubspace_eq _ _
    (C.godementSectionsNativeGradedIso N a) n _ _
    (C.godementSectionsNativeGradedIso_hodge N a p n)

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData