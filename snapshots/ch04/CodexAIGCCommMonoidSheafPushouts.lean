import CodexAIGCCommMonoidPushouts
import Mathlib.Algebra.Category.MonCat.FilteredColimits
import Mathlib.Algebra.Category.MonCat.Limits
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.Topology.Sheaves.Sheaf

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u

namespace CodexAIGC.CommMonoidSheafColimits

/-- The existing filtered-colimit construction gives the required existence
instance for sheafification of commutative monoid presheaves. -/
instance filteredColimits (J : Type u) [SmallCategory J] [IsFiltered J] :
    HasColimitsOfShape J CommMonCat.{u} where
  has_colimit F := HasColimit.mk
    ⟨CommMonCat.FilteredColimits.colimitCocone.{u, u} F,
      CommMonCat.FilteredColimits.colimitCoconeIsColimit.{u, u} F⟩

theorem sheafification (T : TopCat.{u}) :
    HasSheafify (Opens.grothendieckTopology T) CommMonCat.{u} := by
  infer_instance

/-- A pushout is formed in presheaves and then sheafified, using the exact
category of commutative monoid sheaves occurring in Definition 4.13. -/
theorem pushouts (T : TopCat.{u}) :
    HasPushouts (TopCat.Sheaf CommMonCat.{u} T) := by
  letI : HasPushouts CommMonCat.{u} := CommMonoidPushouts.hasPushouts
  letI : HasSheafify (Opens.grothendieckTopology T) CommMonCat.{u} :=
    sheafification T
  change HasPushouts (CategoryTheory.Sheaf (Opens.grothendieckTopology T) CommMonCat.{u})
  infer_instance

end CodexAIGC.CommMonoidSheafColimits

#print axioms CodexAIGC.CommMonoidSheafColimits.sheafification
#print axioms CodexAIGC.CommMonoidSheafColimits.pushouts
