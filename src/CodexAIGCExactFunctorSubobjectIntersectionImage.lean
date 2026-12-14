import CodexAIGCExactFunctorSubquotientIso
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! Prepared and unverified: an actual exact functor preserves actual
subobject intersections and images. These are the operations defining
the induced Hodge filtration on the genuine weight-graded complex. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.ExactFunctorFiltrations
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.PreservesMonomorphisms]
  {A : C}
local instance : PreservesFiniteLimits F :=
  Functor.preservesFiniteLimits_of_preservesHomology F
local instance : PreservesFiniteColimits F :=
  Functor.preservesFiniteColimits_of_preservesHomology F

theorem mappedSubobject_inf (P Q : Subobject A) :
    mappedSubobject F (P ⊓ Q) = mappedSubobject F P ⊓ mappedSubobject F Q := by
  apply le_antisymm
  · exact le_inf (mappedSubobject_monotone F inf_le_left)
      (mappedSubobject_monotone F inf_le_right)
  · let S := mappedSubobject F P ⊓ mappedSubobject F Q
    let a := Subobject.ofLE S (mappedSubobject F P) inf_le_left ≫
      (mappedSubobjectIso F P).hom
    let b := Subobject.ofLE S (mappedSubobject F Q) inf_le_right ≫
      (mappedSubobjectIso F Q).hom
    have hab : a ≫ F.map P.arrow = b ≫ F.map Q.arrow := by
      simp only [a,b,Category.assoc,mappedSubobjectIso_hom_arrow,Subobject.ofLE_arrow]
    let hpb := F.map_isPullback (Subobject.inf_isPullback P Q)
    let l := hpb.lift a b hab
    have hfac : l ≫ F.map (P ⊓ Q).arrow = S.arrow := by
      rw [← Subobject.ofLE_arrow (inf_le_left : P ⊓ Q ≤ P),Functor.map_comp,
        ← Category.assoc]
      dsimp only [l]
      rw [hpb.lift_fst]
      simp only [a,Category.assoc,mappedSubobjectIso_hom_arrow,Subobject.ofLE_arrow]
    simpa only [S,mappedSubobject,Subobject.mk_arrow] using
      (Subobject.mk_le_mk_of_comm l hfac)

theorem mappedSubobject_image {B : C} (f : A ⟶ B) :
    mappedSubobject F (imageSubobject f) = imageSubobject (F.map f) := by
  let e : F.obj (imageSubobject f : C) ≅ image (F.map f) :=
    F.mapIso (imageSubobjectIso f) ≪≫ (PreservesImage.iso F f).symm
  apply Subobject.mk_eq_mk_of_comm _ _ e
  dsimp only [e,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom]
  rw [Category.assoc,PreservesImage.inv_comp_image_ι_map,← Functor.map_comp,
    imageSubobject_arrow]

end CodexAIGC.MixedHodge.ExactFunctorFiltrations
