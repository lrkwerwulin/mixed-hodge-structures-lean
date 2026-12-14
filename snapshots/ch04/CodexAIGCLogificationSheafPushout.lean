import CodexAIGCCommMonoidSheafPushouts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u v

namespace CodexAIGC.LogificationSheafPushout

variable {T : TopCat.{u}}
  [HasWeakSheafify (Opens.grothendieckTopology T) CommMonCat.{v}]

local instance sheafPushouts :
    HasPushouts (TopCat.Sheaf CommMonCat.{v} T) := by
  letI : HasPushouts CommMonCat.{v} := CommMonoidPushouts.hasPushouts
  change HasPushouts (CategoryTheory.Sheaf (Opens.grothendieckTopology T) CommMonCat.{v})
  infer_instance

variable {A B C : TopCat.Sheaf CommMonCat.{v} T}
  (f : A ⟶ B) (g : A ⟶ C)

def underlyingCocone :
    Cocone ((span f g) ⋙ sheafToPresheaf (Opens.grothendieckTopology T) CommMonCat.{v}) :=
  (Cocone.precompose
    (spanCompIso (sheafToPresheaf (Opens.grothendieckTopology T) CommMonCat.{v}) f g).hom).obj
    (colimit.cocone (span f.hom g.hom))

def underlyingIsColimit : IsColimit (underlyingCocone f g) :=
  (IsColimit.precomposeHomEquiv
    (spanCompIso (sheafToPresheaf (Opens.grothendieckTopology T) CommMonCat.{v}) f g)
    (colimit.cocone (span f.hom g.hom))).symm
    (colimit.isColimit (span f.hom g.hom))

/-- Sheafify the actual sectionwise pushout of the underlying presheaves.
The maps from B and C are the canonical adjunction-unit maps. -/
def cocone : PushoutCocone f g :=
  Sheaf.sheafifyCocone (underlyingCocone f g)

def isColimit : IsColimit (cocone f g) :=
  Sheaf.isColimitSheafifyCocone (underlyingCocone f g) (underlyingIsColimit f g)

/-- The chosen sheaf pushout is isomorphic to sheafification of the chosen
presheaf pushout. This will identify the actual associated pre-log carrier. -/
def comparisonIso :
    (presheafToSheaf (Opens.grothendieckTopology T) CommMonCat.{v}).obj
        (pushout f.hom g.hom) ≅ pushout f g :=
  (isColimit f g).coconePointUniqueUpToIso (colimit.isColimit (span f g))

theorem inl_comparison :
    (cocone f g).inl ≫ (comparisonIso f g).hom = pushout.inl f g :=
  (isColimit f g).fac (colimit.cocone (span f g)) WalkingSpan.left

theorem inr_comparison :
    (cocone f g).inr ≫ (comparisonIso f g).hom = pushout.inr f g :=
  (isColimit f g).fac (colimit.cocone (span f g)) WalkingSpan.right

/-- On underlying presheaves, the left map is the original pushout inclusion
followed by the actual sheafification unit. -/
theorem inl_underlying :
    (cocone f g).inl.hom =
      pushout.inl f.hom g.hom ≫
        toSheafify (Opens.grothendieckTopology T) (pushout f.hom g.hom) := by
  simpa [cocone, underlyingCocone, pushout.inl] using
    (Sheaf.sheafifyCocone_ι_app_val (underlyingCocone f g) WalkingSpan.left)

theorem inr_underlying :
    (cocone f g).inr.hom =
      pushout.inr f.hom g.hom ≫
        toSheafify (Opens.grothendieckTopology T) (pushout f.hom g.hom) := by
  simpa [cocone, underlyingCocone, pushout.inr] using
    (Sheaf.sheafifyCocone_ι_app_val (underlyingCocone f g) WalkingSpan.right)

end CodexAIGC.LogificationSheafPushout

#print axioms CodexAIGC.LogificationSheafPushout.comparisonIso
#print axioms CodexAIGC.LogificationSheafPushout.inl_underlying
#print axioms CodexAIGC.LogificationSheafPushout.inr_underlying

section BookUniverse
attribute [local instance] CodexAIGC.CommMonoidSheafColimits.sheafification

example (T : TopCat.{0}) (A B C : TopCat.Sheaf CommMonCat.{0} T)
    (f : A ⟶ B) (g : A ⟶ C) :
    Nonempty ((presheafToSheaf (Opens.grothendieckTopology T) CommMonCat.{0}).obj
      (pushout f.hom g.hom) ≅ pushout f g) :=
  ⟨CodexAIGC.LogificationSheafPushout.comparisonIso f g⟩

end BookUniverse

