import CodexAIGCNativeGodementFamilyExactness
import CodexAIGCNativeGodementAdditiveFunctors
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! Actual: actual all-stalk evaluation preserves finite limits and
colimits. The actual all-stalk/product-skyscraper identification then
proves exactness of the native degree-zero Godement functor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def allStalksEvaluationIso (x : X) :
    allStalksFunctor R X ⋙ (evaluation (Discrete X) (ModuleCat.{u} R)).obj (Discrete.mk x) ≅
      TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙
        TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro A B f; rfl)

instance allStalks_additive : (allStalksFunctor R X).Additive where
  map_add {A B} f g := by
    apply NatTrans.ext
    funext x
    exact CategoryTheory.Functor.map_add
      (TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙
        TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x.as) (f := f) (g := g)

instance allStalks_preservesFiniteLimits : PreservesFiniteLimits (allStalksFunctor R X) :=
  preservesFiniteLimits_of_evaluation (allStalksFunctor R X) (fun x =>
    preservesFiniteLimits_of_natIso (allStalksEvaluationIso R X x.as).symm)

instance allStalks_isLeftAdjoint : (allStalksFunctor R X).IsLeftAdjoint :=
  (allStalksFamilyAdjunction R X).isLeftAdjoint

instance allStalks_preservesHomology : (allStalksFunctor R X).PreservesHomology := by
  infer_instance

instance degreeZero_preservesHomology : (degreeZeroFunctor R X).PreservesHomology := by
  letI : PreservesFiniteLimits (familySkyscraperFunctor R X) :=
    (familySkyscraperFunctor R X).preservesFiniteLimits_of_preservesHomology
  letI : PreservesFiniteColimits (familySkyscraperFunctor R X) :=
    (familySkyscraperFunctor R X).preservesFiniteColimits_of_preservesHomology
  letI := preservesFiniteLimits_of_natIso (familyDegreeZeroIso R X)
  letI := preservesFiniteColimits_of_natIso (familyDegreeZeroIso R X)
  infer_instance

end CodexAIGC.MixedHodge.NativeGodement

