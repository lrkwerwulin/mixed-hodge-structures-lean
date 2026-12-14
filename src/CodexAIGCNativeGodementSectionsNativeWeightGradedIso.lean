import CodexAIGCNativeGodementSectionsStepComposition
import CodexAIGCModuleSubcomplexGradedHodgeDictionary

/-! Prepared, unverified: the actual native module factory weight grade
is canonically ΓTotG of the actual original sheaf weight grade. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations
variable {A : Type*} [Category* A] [Abelian A] {C : A}

def subobjectQuotientIsoOfEq
    (P Q P' Q' : Subobject C) (hp : P = P') (hq : Q = Q')
    (h : P ≤ Q) (h' : P' ≤ Q') :
    cokernel (Subobject.ofLE P Q h) ≅ cokernel (Subobject.ofLE P' Q' h') := by
  subst P'
  subst Q'
  exact Iso.refl _

end CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open NativeModuleSheaves ModuleSubcomplexFiltrations ExactFunctorFiltrations
variable {K : Type} [Field K] {X : TopCat}
local instance : (moduleSectionsComplexFunctor (K := K) (X := X)).PreservesMonomorphisms := by
  dsimp only [moduleSectionsComplexFunctor]
  infer_instance

def BoundedFiltered.godementSectionsWeightGradedIso
    (C : BoundedFiltered K X) (N a : ℤ) [C.complex.IsStrictlyGE N] :
    (C.godementSectionsWeightedWithBound N).weighted.weightGraded a ≅
      (nativeGodementSectionsComplexFunctor K X).obj (C.weight.graded a) := by
  let D := C.godementTotalWithBound N
  let W := D.weight.moduleSectionsSteps
  let hW : Monotone W :=
    (mappedSubobject_monotone (moduleSectionsComplexFunctor (K := K) (X := X))).comp D.weight.monotone
  let hb := D.weight.moduleSectionsSteps_bounded
  exact (categoricalRangeWeightGradedIso W hW hb a).symm ≪≫
    subobjectQuotientIsoOfEq
      (W (a-1)) (W a)
      (mappedSubobject (nativeGodementSectionsComplexFunctor K X) (C.weight.step (a-1)))
      (mappedSubobject (nativeGodementSectionsComplexFunctor K X) (C.weight.step a))
      (C.godementSectionsStep_eq N (a-1)) (C.godementSectionsStep_eq N a)
      (hW (by omega))
      (mappedSubobject_monotone _ (C.weight.monotone (by omega))) ≪≫
    C.weight.nativeGodementSectionsGradedIso a N

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData