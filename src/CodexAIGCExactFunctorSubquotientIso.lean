import CodexAIGCExactFunctorSubobjectMap
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! Prepared: the actual cokernel of a mapped subobject inclusion
is naturally represented by the image of the original cokernel under
an actual exact functor. No associated-graded comparison is an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.ExactFunctorFiltrations
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.PreservesMonomorphisms]
  {A : C}

local instance : PreservesFiniteColimits F :=
  Functor.preservesFiniteColimits_of_preservesHomology F

def mappedSubquotientIso (P Q : Subobject A) (h : P ≤ Q) :
    cokernel (Subobject.ofLE (mappedSubobject F P) (mappedSubobject F Q)
      (mappedSubobject_monotone F h)) ≅
        F.obj (cokernel (Subobject.ofLE P Q h)) :=
  cokernel.mapIso _ (F.map (Subobject.ofLE P Q h))
    (mappedSubobjectIso F P) (mappedSubobjectIso F Q)
    (by rw [mappedSubobject_inclusion F P Q h];
        simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]) ≪≫
  (PreservesCokernel.iso F (Subobject.ofLE P Q h)).symm

@[reassoc]
lemma mappedSubquotientIso_projection (P Q : Subobject A) (h : P ≤ Q) :
    cokernel.π (Subobject.ofLE (mappedSubobject F P) (mappedSubobject F Q)
      (mappedSubobject_monotone F h)) ≫ (mappedSubquotientIso F P Q h).hom =
      (mappedSubobjectIso F Q).hom ≫ F.map (cokernel.π (Subobject.ofLE P Q h)) := by
  simp [mappedSubquotientIso,Category.assoc,PreservesCokernel.iso_inv]

end CodexAIGC.MixedHodge.ExactFunctorFiltrations
