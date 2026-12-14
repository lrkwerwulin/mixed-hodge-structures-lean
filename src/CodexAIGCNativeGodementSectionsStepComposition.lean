import CodexAIGCNativeGodementSectionsFiltrationRealization
import CodexAIGCSubobjectFunctorComposition
import CodexAIGCNativeGodementSectionsLeftExactImages

/-! Prepared, unverified: successive TotG/Γ selected subcomplexes and
those of the actual composite functor define equal actual subobjects. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory CategoryTheory.Limits ExactFunctorFiltrations NativeModuleSheaves
variable {K : Type} [Field K] {X : TopCat}
local instance : PreservesFiniteLimits (NativeGodement.totalResolutionFunctor K X) :=
  Functor.preservesFiniteLimits_of_preservesHomology _
local instance : (NativeGodement.totalResolutionFunctor K X).PreservesMonomorphisms := by
  infer_instance
local instance : (moduleSectionsComplexFunctor (K := K) (X := X)).PreservesMonomorphisms := by
  dsimp only [moduleSectionsComplexFunctor]
  infer_instance

lemma BoundedFiltered.godementSectionsStep_eq
    (C : BoundedFiltered K X) (N a : ℤ) [C.complex.IsStrictlyGE N] :
    (C.godementTotalWithBound N).weight.moduleSectionsSteps a =
      mappedSubobject (nativeGodementSectionsComplexFunctor K X) (C.weight.step a) := by
  change mappedSubobject ((nativeGlobalSections K X).mapHomologicalComplex (.up ℤ))
      (mappedSubobject (nativeGodementTotalComplexFunctor K X) (C.weight.step a)) =
    mappedSubobject (nativeGodementTotalComplexFunctor K X ⋙
      (nativeGlobalSections K X).mapHomologicalComplex (.up ℤ)) (C.weight.step a)
  exact mappedSubobject_comp _ _ _

lemma BoundedBifiltered.godementSectionsWeightStep_eq
    (C : BoundedBifiltered K X) (N a : ℤ) [C.complex.IsStrictlyGE N] :
    (C.godementTotalWithBound N).weight.moduleSectionsSteps a =
      mappedSubobject (nativeGodementSectionsComplexFunctor K X) (C.weight.step a) := by
  change mappedSubobject ((nativeGlobalSections K X).mapHomologicalComplex (.up ℤ))
      (mappedSubobject (nativeGodementTotalComplexFunctor K X) (C.weight.step a)) =
    mappedSubobject (nativeGodementTotalComplexFunctor K X ⋙
      (nativeGlobalSections K X).mapHomologicalComplex (.up ℤ)) (C.weight.step a)
  exact mappedSubobject_comp _ _ _

lemma BoundedBifiltered.godementSectionsHodgeStep_eq
    (C : BoundedBifiltered K X) (N p : ℤ) [C.complex.IsStrictlyGE N] :
    (C.godementTotalWithBound N).hodge.moduleSectionsSteps p =
      mappedSubobject (nativeGodementSectionsComplexFunctor K X) (C.hodge.step p) := by
  change mappedSubobject ((nativeGlobalSections K X).mapHomologicalComplex (.up ℤ))
      (mappedSubobject (nativeGodementTotalComplexFunctor K X) (C.hodge.step p)) =
    mappedSubobject (nativeGodementTotalComplexFunctor K X ⋙
      (nativeGlobalSections K X).mapHomologicalComplex (.up ℤ)) (C.hodge.step p)
  exact mappedSubobject_comp _ _ _

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData