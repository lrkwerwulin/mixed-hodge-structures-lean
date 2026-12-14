import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Whiskering

/-! Actual: postcomposition by an actual exact additive
functor is exact on a functor category. The claim follows from the actual
evaluation comparison and preservation of finite limits and colimits. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.ExactFunctorFiltrations
variable (C : Type*) {D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian D] [Abelian E] (F : D ⥤ E) [F.Additive] [F.PreservesHomology]

def exactPostcompositionFunctor : (C ⥤ D) ⥤ (C ⥤ E) where
  obj G := G ⋙ F
  map α := Functor.whiskerRight α F
  map_id _ := by ext c; exact CategoryTheory.Functor.map_id F _
  map_comp _ _ := by ext c; exact CategoryTheory.Functor.map_comp F _ _

instance exactPostcompositionFunctor_additive : (exactPostcompositionFunctor C F).Additive where
  map_add {A B} f g := by
    ext c
    exact CategoryTheory.Functor.map_add F (f := f.app c) (g := g.app c)

def exactPostcompositionEvaluationIso (c : C) :
    exactPostcompositionFunctor C F ⋙ (evaluation C E).obj c ≅
      (evaluation C D).obj c ⋙ F :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro A B f; simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl)

instance exactPostcompositionFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (exactPostcompositionFunctor C F) := by
  letI : PreservesFiniteLimits F := F.preservesFiniteLimits_of_preservesHomology
  refine ⟨fun J _ _ => ?_⟩
  exact preservesLimitsOfShape_of_evaluation _ J (fun c =>
    preservesLimitsOfShape_of_natIso (exactPostcompositionEvaluationIso C F c).symm)

instance exactPostcompositionFunctor_preservesFiniteColimits :
    PreservesFiniteColimits (exactPostcompositionFunctor C F) := by
  letI : PreservesFiniteColimits F := F.preservesFiniteColimits_of_preservesHomology
  refine ⟨fun J _ _ => ?_⟩
  exact preservesColimitsOfShape_of_evaluation _ J (fun c =>
    preservesColimitsOfShape_of_natIso (exactPostcompositionEvaluationIso C F c).symm)

instance exactPostcompositionFunctor_preservesHomology :
    (exactPostcompositionFunctor C F).PreservesHomology := by infer_instance

end CodexAIGC.MixedHodge.ExactFunctorFiltrations



