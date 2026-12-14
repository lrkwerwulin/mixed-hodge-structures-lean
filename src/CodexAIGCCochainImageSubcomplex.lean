import CodexAIGCSubcomplexOfDegreeSubobjects

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.CochainImageSubcomplex

theorem image_postcomp {A : Type*} [Category A] [Abelian A]
    {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso g] :
    imageSubobject (f ≫ g) = (Subobject.map g).obj (imageSubobject f) := by
  change Subobject.mk (image.ι (f ≫ g)) = (Subobject.map g).obj (Subobject.mk (image.ι f))
  rw [Subobject.map_mk]
  symm
  exact Subobject.mk_eq_mk_of_comm _ _ (image.compIso f g)
    (image.compIso_hom_comp_image_ι f g)

theorem exists_image {A : Type*} [Category A] [Abelian A]
    {C K : CochainComplex A ℤ} (u : K ⟶ C) :
    ∃ S : Subobject C, ∀ n : ℤ, imageSubobject (S.arrow.f n) = imageSubobject (u.f n) := by
  apply SubcomplexOfDegreeSubobjects.exists_subcomplex C (fun n => imageSubobject (u.f n))
  intro n
  let sq : Arrow.mk (u.f n) ⟶ Arrow.mk (u.f (n+1)) :=
    Arrow.homMk (K.d n (n+1)) (C.d n (n+1)) (u.comm n (n+1)).symm
  have h : imageSubobjectMap sq ≫ (imageSubobject (u.f (n+1))).arrow =
      (imageSubobject (u.f n)).arrow ≫ C.d n (n+1) := imageSubobjectMap_arrow sq
  rw [← h]
  exact Subobject.factors_comp_arrow _

end CodexAIGC.CochainImageSubcomplex
