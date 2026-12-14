import CodexAIGCRealSheafificationUnitKernel
import Mathlib.Algebra.Homology.Functor
import Mathlib.CategoryTheory.Sites.Abelian

/-! The actual presheaf sheafification unit, evaluated on open sections,
as a native cochain map. Both complexes and the map use the existing
sheafification functor and its adjunction unit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.RealSheafificationCochains
variable {M : Type} [TopologicalSpace M]

def sectionsComplex
    (C : CochainComplex (TopCat.Presheaf (ModuleCat ℝ) (TopCat.of M)) ℕ)
    (U : Opens M) : CochainComplex (ModuleCat ℝ) ℕ :=
  (((evaluation (Opens M)ᵒᵖ (ModuleCat ℝ)).obj (op U)).mapHomologicalComplex
    (.up ℕ)).obj C

def sheafifiedSectionsComplex
    (C : CochainComplex (TopCat.Presheaf (ModuleCat ℝ) (TopCat.of M)) ℕ)
    (U : Opens M) : CochainComplex (ModuleCat ℝ) ℕ :=
  sectionsComplex
    (((sheafification (Opens.grothendieckTopology (TopCat.of M))
      (ModuleCat ℝ)).mapHomologicalComplex (.up ℕ)).obj C) U

def unitSectionsMap
    (C : CochainComplex (TopCat.Presheaf (ModuleCat ℝ) (TopCat.of M)) ℕ)
    (U : Opens M) : sectionsComplex C U ⟶ sheafifiedSectionsComplex C U :=
  (((evaluation (Opens M)ᵒᵖ (ModuleCat ℝ)).obj (op U)).mapHomologicalComplex
    (.up ℕ)).map
      ((NatTrans.mapHomologicalComplex
        (sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of M))
          (ModuleCat ℝ)).unit (.up ℕ)).app C)

lemma unitSectionsMap_f
    (C : CochainComplex (TopCat.Presheaf (ModuleCat ℝ) (TopCat.of M)) ℕ)
    (U : Opens M) (n : ℕ) :
    (unitSectionsMap C U).f n =
      (toSheafify (Opens.grothendieckTopology (TopCat.of M)) (C.X n)).app (op U) := rfl

lemma unitSectionsMap_zero_iff_local_restrictions
    (C : CochainComplex (TopCat.Presheaf (ModuleCat ℝ) (TopCat.of M)) ℕ)
    (U : Opens M) (n : ℕ) (s : C.X n |>.obj (op U)) :
    ((unitSectionsMap C U).f n) s = 0 ↔
      ∀ x : M, x ∈ U → ∃ (V : Opens M) (hVU : V ≤ U),
        x ∈ V ∧ (C.X n).map (homOfLE hVU).op s = 0 :=
  SmoothSingular.realSheafificationUnit_zero_iff_local_restrictions (C.X n) U s

end CodexAIGC.MixedHodge.RealSheafificationCochains
