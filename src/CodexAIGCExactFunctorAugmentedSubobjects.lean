import CodexAIGCExactFunctorSubquotientIso

/-! Prepared, unverified: a genuine natural augmentation induces actual
subobject and subquotient arrows. The latter agrees, under the proved
canonical cokernel isomorphism, with augmentation of the original quotient. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.ExactFunctorFiltrations
variable {C : Type*} [Category* C] [Abelian C]
  (F : C ⥤ C) [F.Additive] [F.PreservesHomology] [F.PreservesMonomorphisms]
  (α : 𝟭 C ⟶ F) {A : C}

def augmentationSubobjectArrow (P : Subobject A) :
    (P : C) ⟶ (mappedSubobject F P : C) :=
  α.app (P : C) ≫ (mappedSubobjectIso F P).inv

omit [Abelian C] [F.Additive] [F.PreservesHomology] in
@[reassoc]
lemma augmentationSubobjectArrow_arrow (P : Subobject A) :
    augmentationSubobjectArrow F α P ≫ (mappedSubobject F P).arrow =
      P.arrow ≫ α.app A := by
  rw [augmentationSubobjectArrow,Category.assoc,mappedSubobjectIso_inv_arrow]
  exact (α.naturality P.arrow).symm

omit [Abelian C] [F.Additive] [F.PreservesHomology] in
lemma augmentationSubobjectArrow_inclusion (P Q : Subobject A) (h : P ≤ Q) :
    Subobject.ofLE P Q h ≫ augmentationSubobjectArrow F α Q =
      augmentationSubobjectArrow F α P ≫
        Subobject.ofLE (mappedSubobject F P) (mappedSubobject F Q)
          (mappedSubobject_monotone F h) := by
  apply (cancel_mono (mappedSubobject F Q).arrow).mp
  simp only [Category.assoc,augmentationSubobjectArrow_arrow,
    Subobject.ofLE_arrow_assoc,Subobject.ofLE_arrow]

def augmentationSubquotientArrow (P Q : Subobject A) (h : P ≤ Q) :
    cokernel (Subobject.ofLE P Q h) ⟶
      cokernel (Subobject.ofLE (mappedSubobject F P) (mappedSubobject F Q)
        (mappedSubobject_monotone F h)) :=
  cokernel.map _ _ (augmentationSubobjectArrow F α P)
    (augmentationSubobjectArrow F α Q)
    (augmentationSubobjectArrow_inclusion F α P Q h)

@[reassoc]
lemma augmentationSubquotientArrow_comparison (P Q : Subobject A) (h : P ≤ Q) :
    augmentationSubquotientArrow F α P Q h ≫ (mappedSubquotientIso F P Q h).hom =
      α.app (cokernel (Subobject.ofLE P Q h)) := by
  apply (cancel_epi (cokernel.π (Subobject.ofLE P Q h))).mp
  unfold augmentationSubquotientArrow
  rw [← Category.assoc,cokernel.π_desc]
  rw [Category.assoc,mappedSubquotientIso_projection]
  simp only [augmentationSubobjectArrow,Category.assoc,Iso.inv_hom_id_assoc]
  exact (α.naturality (cokernel.π (Subobject.ofLE P Q h))).symm

end CodexAIGC.MixedHodge.ExactFunctorFiltrations
