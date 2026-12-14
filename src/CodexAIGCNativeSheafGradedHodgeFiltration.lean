import CodexAIGCExactFunctorSubquotientHodgeExtremes
import CodexAIGCNativeSheafWeightedComparisonGrading
import CodexAIGCNativeGodementSectionsBifilteredGradeIso
import CodexAIGCNativeSingleFilteredSheafRealization

/-! Prepared, unverified: the actual intersection/projection images form
an antitone, degreewise bounded F on original sheaf GrW. Bounds are proved
from the source F bounds using exact degree evaluation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open NativeModuleSheaves ExactFunctorFiltrations
variable {X : TopCat}

def BoundedBifiltered.gradedHodgeFiltration (C : BoundedBifiltered ℂ X) (a : ℤ) :
    Decreasing ℂ X (C.weight.graded a) where
  step p := C.gradedHodgeStep a p
  antitone p q hpq := subquotientHodgeStep_mono _ _ _ _ _ (C.hodge.antitone hpq)
  degree_lower i := by
    obtain ⟨p,hp⟩ := C.hodge.degree_lower i
    letI := hp
    let E := HomologicalComplex.eval (ModuleSheaf ℂ X) (.up ℤ) i
    letI : IsIso (E.map (C.hodge.step p).arrow) := by
      change IsIso ((C.hodge.step p).arrow.f i)
      exact hp
    have ht := mappedSubquotientHodgeStep_arrow_isIso E
      (C.weight.step (a-1)) (C.weight.step a) (C.hodge.step p)
      (C.weight.monotone (by omega))
    exact ⟨p,ht⟩
  degree_upper i := by
    obtain ⟨p,hp⟩ := C.hodge.degree_upper i
    let E := HomologicalComplex.eval (ModuleSheaf ℂ X) (.up ℤ) i
    have ht := mappedSubquotientHodgeStep_isZero E
      (C.weight.step (a-1)) (C.weight.step a) (C.hodge.step p)
      (C.weight.monotone (by omega)) hp
    exact ⟨p,ht⟩

def BoundedBifiltered.gradedSingleFilteredSheafComplex
    (C : BoundedBifiltered ℂ X) (a : ℤ) : SingleFilteredSheafComplex (X := X) where
  source := weightedGradedPlus C.weightFrontend a
  hodge := C.gradedHodgeFiltration a

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData