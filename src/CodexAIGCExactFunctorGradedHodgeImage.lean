import CodexAIGCExactFunctorSubobjectIntersectionImage

/-! Prepared, unverified: an actual exact functor identifies the induced
Hodge subobject of a mapped weight subquotient with the mapped original
Hodge subobject. Both filtrations are actual intersection/projection images;
their desired compatibility is proved rather than supplied as a hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.ExactFunctorFiltrations
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

lemma imageSubobject_map_iso {A B B' : D} (f : A ⟶ B) (e : B ≅ B') :
    (Subobject.map e.hom).obj (imageSubobject f) = imageSubobject (f ≫ e.hom) := by
  rw [← Subobject.mk_arrow (imageSubobject f),Subobject.map_mk]
  change Subobject.mk ((imageSubobject f).arrow ≫ e.hom) =
    Subobject.mk (image.ι (f ≫ e.hom))
  apply Subobject.mk_eq_mk_of_comm _ _
    (imageSubobjectIso f ≪≫ image.compIso f e.hom)
  rw [Iso.trans_hom,Category.assoc,image.compIso_hom_comp_image_ι,
    ← Category.assoc,imageSubobject_arrow]

def subquotientHodgeStep {A : C} (P Q H : Subobject A) (h : P ≤ Q) :
    Subobject (cokernel (Subobject.ofLE P Q h)) :=
  imageSubobject (Subobject.ofLE (Q ⊓ H) Q inf_le_left ≫
    cokernel.π (Subobject.ofLE P Q h))

omit [Abelian D] in
@[reassoc]
lemma subobjectEqIso_ofLE {B : D} (P Q T : Subobject B) (h : P = Q)
    (hp : P ≤ T) (hq : Q ≤ T) :
    (eqToIso (congrArg Subobject.underlying.obj h)).hom ≫
      Subobject.ofLE Q T hq = Subobject.ofLE P T hp := by
  subst Q
  simp

variable (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.PreservesMonomorphisms]
  {A : C}

theorem mappedSubquotientHodgeStep (P Q H : Subobject A) (h : P ≤ Q) :
    (Subobject.map (mappedSubquotientIso F P Q h).hom).obj
      (subquotientHodgeStep (mappedSubobject F P) (mappedSubobject F Q)
        (mappedSubobject F H) (mappedSubobject_monotone F h)) =
      mappedSubobject F (subquotientHodgeStep P Q H h) := by
  let U := mappedSubobject F (Q ⊓ H)
  let V := mappedSubobject F Q ⊓ mappedSubobject F H
  have hi : U = V := mappedSubobject_inf F Q H
  have hu : U ≤ mappedSubobject F Q :=
    mappedSubobject_monotone F (inf_le_left : Q ⊓ H ≤ Q)
  let e : (U : D) ≅ (V : D) := eqToIso (congrArg Subobject.underlying.obj hi)
  let g := Subobject.ofLE V (mappedSubobject F Q) inf_le_left ≫
    cokernel.π (Subobject.ofLE (mappedSubobject F P) (mappedSubobject F Q)
      (mappedSubobject_monotone F h))
  let f := Subobject.ofLE (Q ⊓ H) Q inf_le_left ≫
    cokernel.π (Subobject.ofLE P Q h)
  have hc :
      e.hom ≫ (g ≫ (mappedSubquotientIso F P Q h).hom) =
      (mappedSubobjectIso F (Q ⊓ H)).hom ≫
        F.map f := by
    dsimp only [e,g]
    rw [Category.assoc,subobjectEqIso_ofLE_assoc U V (mappedSubobject F Q) hi hu
      inf_le_left]
    rw [mappedSubquotientIso_projection,
      mappedSubobject_inclusion F (Q ⊓ H) Q (inf_le_left : Q ⊓ H ≤ Q)]
    simp only [Category.assoc,Iso.inv_hom_id_assoc,← Functor.map_comp,f]
  change (Subobject.map (mappedSubquotientIso F P Q h).hom).obj
    (imageSubobject g) = mappedSubobject F (imageSubobject f)
  rw [imageSubobject_map_iso]
  calc
    imageSubobject (g ≫ (mappedSubquotientIso F P Q h).hom) =
        imageSubobject (e.hom ≫ (g ≫ (mappedSubquotientIso F P Q h).hom)) :=
      (imageSubobject_iso_comp e.hom _).symm
    _ = imageSubobject ((mappedSubobjectIso F (Q ⊓ H)).hom ≫ F.map f) :=
      congrArg (fun t : (U : D) ⟶ F.obj (cokernel (Subobject.ofLE P Q h)) =>
        imageSubobject t) hc
    _ = imageSubobject (F.map f) := imageSubobject_iso_comp _ _
    _ = mappedSubobject F (imageSubobject f) := (mappedSubobject_image F f).symm

end CodexAIGC.MixedHodge.ExactFunctorFiltrations
