import CodexAIGCExactFunctorGradedHodgeImage
import CodexAIGCExactFunctorAugmentedSubobjects

/-! Actual: a genuine natural augmentation induces maps on
actual intersection-image Hodge subobjects of actual weight subquotients. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.ExactFunctorFiltrations
variable {C : Type*} [Category* C] [Abelian C]
  (F : C ⥤ C) [F.Additive] [F.PreservesHomology] [F.PreservesMonomorphisms]
  (α : 𝟭 C ⟶ F) {A : C}

def augmentationIntersectionArrow (Q H : Subobject A) :
    (Subobject.underlying.obj (Q ⊓ H)) ⟶
      (Subobject.underlying.obj (mappedSubobject F Q ⊓ mappedSubobject F H)) :=
  augmentationSubobjectArrow F α (Q ⊓ H) ≫
    (eqToIso (congrArg Subobject.underlying.obj (mappedSubobject_inf F Q H))).hom

lemma augmentationIntersectionArrow_inclusion (Q H : Subobject A) :
    augmentationIntersectionArrow F α Q H ≫
        Subobject.ofLE (mappedSubobject F Q ⊓ mappedSubobject F H)
          (mappedSubobject F Q) inf_le_left =
    Subobject.ofLE (Q ⊓ H) Q inf_le_left ≫ augmentationSubobjectArrow F α Q := by
  unfold augmentationIntersectionArrow
  rw [Category.assoc, subobjectEqIso_ofLE (mappedSubobject F (Q ⊓ H))
    (mappedSubobject F Q ⊓ mappedSubobject F H) (mappedSubobject F Q)
    (mappedSubobject_inf F Q H) (mappedSubobject_monotone F inf_le_left) inf_le_left]
  exact (augmentationSubobjectArrow_inclusion F α (Q ⊓ H) Q inf_le_left).symm

def augmentationHodgeImageSquare (P Q H : Subobject A) (h : P ≤ Q) :
    Arrow.mk (Subobject.ofLE (Q ⊓ H) Q inf_le_left ≫
      cokernel.π (Subobject.ofLE P Q h)) ⟶
    Arrow.mk (Subobject.ofLE (mappedSubobject F Q ⊓ mappedSubobject F H)
      (mappedSubobject F Q) inf_le_left ≫
      cokernel.π (Subobject.ofLE (mappedSubobject F P) (mappedSubobject F Q)
        (mappedSubobject_monotone F h))) :=
  Arrow.homMk' (augmentationIntersectionArrow F α Q H)
    (augmentationSubquotientArrow F α P Q h) (by
      rw [← Category.assoc, augmentationIntersectionArrow_inclusion, Category.assoc]
      simp only [augmentationSubquotientArrow, cokernel.map, cokernel.π_desc,
        Category.assoc])

def augmentationSubquotientHodgeArrow (P Q H : Subobject A) (h : P ≤ Q) :
    (subquotientHodgeStep P Q H h : C) ⟶
    (subquotientHodgeStep (mappedSubobject F P) (mappedSubobject F Q)
      (mappedSubobject F H) (mappedSubobject_monotone F h) : C) :=
  imageSubobjectMap (augmentationHodgeImageSquare F α P Q H h)

@[reassoc] lemma augmentationSubquotientHodgeArrow_arrow
    (P Q H : Subobject A) (h : P ≤ Q) :
    augmentationSubquotientHodgeArrow F α P Q H h ≫
      (subquotientHodgeStep (mappedSubobject F P) (mappedSubobject F Q)
        (mappedSubobject F H) (mappedSubobject_monotone F h)).arrow =
    (subquotientHodgeStep P Q H h).arrow ≫ augmentationSubquotientArrow F α P Q h :=
  imageSubobjectMap_arrow (augmentationHodgeImageSquare F α P Q H h)

end CodexAIGC.MixedHodge.ExactFunctorFiltrations



