import CodexAIGCFinitePureGrothendieckGroup

/-! The actual associated-graded map on rational MHS K0.
The inverse requires the finite rational pure-family realization. -/
noncomputable section
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
namespace MixedGrothendieckGroup

def gradedInvariant : AdditiveInvariant.{u} FinitePureGrothendieckGroup.{u} where
  value X := FinitePureGrothendieckGroup.objectClass (FinitePureGradedCat.gradedObject X)
  iso e := FinitePureGrothendieckGroup.objectClass_iso
    (FinitePureGradedCat.gradedFunctor.mapIso e)
  shortExact f g h := FinitePureGrothendieckGroup.objectClass_shortExact _ _
    (FinitePureGradedCat.gradedMap_shortExact f g h)

def gradedHom : MixedGrothendieckGroup.{u} →+ FinitePureGrothendieckGroup.{u} :=
  lift gradedInvariant

@[simp] theorem gradedHom_objectClass (X : MixedHodgeCat.{u}) :
    gradedHom (objectClass X) =
      FinitePureGrothendieckGroup.objectClass (FinitePureGradedCat.gradedObject X) :=
  lift_objectClass gradedInvariant X

end MixedGrothendieckGroup
end CodexAIGC.MixedHodge
