import CodexAIGCNativeGodementDegreeZeroExactness

/-! Actual: every actual stalk of the Godement unit has
a genuine retraction natural in the original sheaf. The point projection
and the actual stalk/skyscraper counit give the map; the real adjunction
triangle gives its retraction identity. No total homotopy is asserted. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

abbrev godementStalkFunctor (x : X) : SheafCategory R X ⥤ ModuleCat.{u} R :=
  TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x

def stalkRetraction (x : X) :
    degreeZeroFunctor R X ⋙ godementStalkFunctor R X x ⟶ godementStalkFunctor R X x where
  app A := (godementStalkFunctor R X x).map ((projection R X x).app A) ≫
    (stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} R) x).counit.app
      ((godementStalkFunctor R X x).obj A)
  naturality A B f := by
    let L := godementStalkFunctor R X x
    let adj := stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} R) x
    change L.map ((degreeZeroFunctor R X).map f) ≫
      (L.map ((projection R X x).app B) ≫ adj.counit.app (L.obj B)) =
      (L.map ((projection R X x).app A) ≫ adj.counit.app (L.obj A)) ≫ L.map f
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp,
      (projection R X x).naturality, CategoryTheory.Functor.map_comp]
    simp only [Category.assoc]
    congr 1
    simpa only [pointFunctor, godementStalkFunctor, L, Functor.comp_map, Functor.id_map] using
      adj.counit.naturality (L.map f)

@[reassoc]
lemma stalkAugmentation_retraction (x : X) (A : SheafCategory R X) :
    (godementStalkFunctor R X x).map ((augmentation R X).app A) ≫
      (stalkRetraction R X x).app A = 𝟙 _ := by
  change (godementStalkFunctor R X x).map ((augmentation R X).app A) ≫
    ((godementStalkFunctor R X x).map ((projection R X x).app A) ≫
      (stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} R) x).counit.app
        ((godementStalkFunctor R X x).obj A)) = 𝟙 _
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, augmentation_projection_app]
  exact (stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} R) x).left_triangle_components A

end CodexAIGC.MixedHodge.NativeGodement



