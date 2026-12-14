import CodexAIGCKoszulPresheafOutgoing
import CodexAIGCSheafifiedLocalExactness

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace CodexAIGC.KoszulCohomologyNaturality

variable {T : TopCat.{0}}

private theorem sheafifyZero (T : TopCat.{0}) :
    (SheafifiedLocalExactness.sheafify ℚ T).PreservesZeroMorphisms :=
  ⟨fun U V => (SheafifiedLocalExactness.sheafify ℚ T).map_zero U V⟩

/-- For rational module presheaves, sheafification commutes with short-complex
homology. This applies to the original adjacent Koszul maps via their presheaf
model, including the complexes obtained by adjoining a zero term. -/
def sheafHomologyIso (S : ShortComplex (T.Presheaf (ModuleCat ℚ))) :
    letI := sheafifyZero T
    (S.map (SheafifiedLocalExactness.sheafify ℚ T)).homology ≅
      (SheafifiedLocalExactness.sheafify ℚ T).obj S.homology := by
  let F := SheafifiedLocalExactness.sheafify ℚ T
  letI : F.PreservesZeroMorphisms := sheafifyZero T
  letI : F.IsLeftAdjoint :=
    (sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat ℚ)).isLeftAdjoint
  haveI : F.PreservesHomology :=
    ((Functor.exact_tfae F).out 3 2).mp
      (show PreservesFiniteLimits F ∧ PreservesFiniteColimits F from ⟨inferInstance, inferInstance⟩)
  exact S.mapHomologyIso F

#print axioms sheafHomologyIso

end CodexAIGC.KoszulCohomologyNaturality

