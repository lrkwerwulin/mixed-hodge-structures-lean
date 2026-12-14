import CodexAIGCNativeGodementSectionsNativeGradedHodgeSquare

/-! Prepared, unverified: the native complex-valued GrW frontend and
its actual induced F, identified with ΓTotG of the original sheaf GrW/F. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open NativeModuleSheaves ModuleSubcomplexFiltrations ExactFunctorFiltrations
variable {X : TopCat}

def BoundedBifiltered.godementSectionsNativeGradedIso
    (C : BoundedBifiltered ℂ X) (N a : ℤ) [C.complex.IsStrictlyGE N] :
    ((C.godementSectionsNativeWithBound N).nativeGraded a).complex ≅
      (nativeGodementSectionsComplexFunctor ℂ X).obj (C.weight.graded a) :=
  C.godementSectionsWeightGradedIso N a

lemma BoundedBifiltered.godementSectionsNativeGradedIso_hodge
    (C : BoundedBifiltered ℂ X) (N a p i : ℤ) [C.complex.IsStrictlyGE N] :
    ((((C.godementSectionsNativeWithBound N).nativeGraded a).filtration i).step p).map
      ((C.godementSectionsNativeGradedIso N a).hom.f i).hom =
    termRange (mappedSubobject (nativeGodementSectionsComplexFunctor ℂ X)
      (C.gradedHodgeStep a p)) i :=
  C.godementSectionsWeightGradedIso_hodge N a p i

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData