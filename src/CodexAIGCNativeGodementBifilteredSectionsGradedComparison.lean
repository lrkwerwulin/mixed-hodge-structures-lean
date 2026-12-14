import CodexAIGCNativeGodementSectionsGradedHodgeImage

/-! Prepared, unverified: the actual bifiltered sheaf frontend's induced
GrW Hodge image is transported by the canonical Γ-total graded isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory CategoryTheory.Limits ExactFunctorFiltrations NativeModuleSheaves
variable {R : Type} [CommRing R] {X : TopCat}

def BoundedBifiltered.nativeGodementGradedHodgeStep
    (C : BoundedBifiltered R X) (a p : ℤ) :
    Subobject (cokernel (Subobject.ofLE
      (mappedSubobject (nativeGodementSectionsComplexFunctor R X) (C.weight.step (a-1)))
      (mappedSubobject (nativeGodementSectionsComplexFunctor R X) (C.weight.step a))
      (mappedSubobject_monotone _ (C.weight.monotone (by omega))))) :=
  subquotientHodgeStep
    (mappedSubobject (nativeGodementSectionsComplexFunctor R X) (C.weight.step (a-1)))
    (mappedSubobject (nativeGodementSectionsComplexFunctor R X) (C.weight.step a))
    (mappedSubobject (nativeGodementSectionsComplexFunctor R X) (C.hodge.step p))
    (mappedSubobject_monotone _ (C.weight.monotone (by omega)))

lemma BoundedBifiltered.nativeGodementGradedHodgeStep_transport
    (C : BoundedBifiltered R X) (a p d : ℤ) [C.complex.IsStrictlyGE d] :
    (Subobject.map (C.weight.nativeGodementSectionsGradedIso a d).hom).obj
      (C.nativeGodementGradedHodgeStep a p) =
    mappedSubobject (nativeGodementSectionsComplexFunctor R X) (C.gradedHodgeStep a p) :=
  nativeGodementSections_subquotientHodgeStep R X
    (C.weight.step (a-1)) (C.weight.step a) (C.hodge.step p)
    (C.weight.monotone (by omega)) d

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData