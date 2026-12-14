import CodexAIGCRealSheafificationSectionsCochainMap

/-! Naturality of the genuine sheafification adjunction unit on whole
native cochain maps, evaluated on any prescribed open set. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.RealSheafificationCochains
variable {M : Type} [TopologicalSpace M]
  {C D : CochainComplex (TopCat.Presheaf (ModuleCat ℝ) (TopCat.of M)) ℕ}

def sectionsMap (f : C ⟶ D) (U : Opens M) : sectionsComplex C U ⟶ sectionsComplex D U :=
  (((evaluation (Opens M)ᵒᵖ (ModuleCat ℝ)).obj (op U)).mapHomologicalComplex
    (.up ℕ)).map f

def sheafifiedSectionsMap (f : C ⟶ D) (U : Opens M) :
    sheafifiedSectionsComplex C U ⟶ sheafifiedSectionsComplex D U :=
  sectionsMap
    (((sheafification (Opens.grothendieckTopology (TopCat.of M))
      (ModuleCat ℝ)).mapHomologicalComplex (.up ℕ)).map f) U

lemma unitSectionsMap_naturality (f : C ⟶ D) (U : Opens M) :
    sectionsMap f U ≫ unitSectionsMap D U =
      unitSectionsMap C U ≫ sheafifiedSectionsMap f U := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact congrArg (fun t => t.app (op U))
    (toSheafify_naturality (Opens.grothendieckTopology (TopCat.of M)) (f.f n))

end CodexAIGC.MixedHodge.RealSheafificationCochains
