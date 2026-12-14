import CodexAIGCSubcomplexOfDegreeSubobjects
import CodexAIGCExactFunctorComplexSubobjects
import CodexAIGCExactFunctorSubobjectIntersectionImage
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.CanonicalFunctorFiltration
open MixedHodge.ExactFunctorFiltrations
variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive] [F.PreservesHomology] [F.PreservesMonomorphisms]

local instance : PreservesFiniteLimits F := Functor.preservesFiniteLimits_of_preservesHomology F

theorem mapped_kernel {X Y : A} (f : X ⟶ Y) :
    mappedSubobject F (kernelSubobject f) = kernelSubobject (F.map f) := by
  let e : F.obj (kernelSubobject f : A) ≅ kernel (F.map f) :=
    F.mapIso (kernelSubobjectIso f) ≪≫ asIso (kernelComparison f F)
  apply Subobject.mk_eq_mk_of_comm _ _ e
  dsimp only [e,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,asIso_hom]
  rw [Category.assoc,kernelComparison_comp_ι,← Functor.map_comp,kernelSubobject_arrow]

theorem condition {C : CochainComplex A ℤ} (m : ℤ) (S : Subobject C)
    (hS : SubcomplexOfDegreeSubobjects.CanonicalCondition C m S) :
    SubcomplexOfDegreeSubobjects.CanonicalCondition
      ((F.mapHomologicalComplex (.up ℤ)).obj C) m
        (mappedSubobject (F.mapHomologicalComplex (.up ℤ)) S) := by
  intro n
  refine ⟨?_,?_,?_⟩
  · intro hn
    letI := (hS n).1 hn
    exact mappedSubcomplexArrow_isIso F (.up ℤ) S n
  · intro hn
    have h := congrArg (fun f => f.f n)
      (mappedSubobjectIso_hom_arrow (F.mapHomologicalComplex (.up ℤ)) S)
    change (mappedSubcomplexTermIso F (.up ℤ) S n).hom ≫ F.map (S.arrow.f n) =
      (mappedSubobject (F.mapHomologicalComplex (.up ℤ)) S).arrow.f n at h
    have hi := congrArg (fun u => imageSubobject u) h
    calc
      _ = imageSubobject ((mappedSubcomplexTermIso F (.up ℤ) S n).hom ≫ F.map (S.arrow.f n)) := hi.symm
      _ = imageSubobject (F.map (S.arrow.f n)) := imageSubobject_iso_comp _ _
      _ = mappedSubobject F (imageSubobject (S.arrow.f n)) := (mappedSubobject_image F _).symm
      _ = mappedSubobject F (kernelSubobject (C.d n (n+1))) := congrArg (mappedSubobject F) ((hS n).2.1 hn)
      _ = kernelSubobject (F.map (C.d n (n+1))) := mapped_kernel F _
      _ = _ := rfl
  · intro hn
    exact mappedSubcomplexTerm_isZero F (.up ℤ) S n ((hS n).2.2 hn)

end CodexAIGC.CanonicalFunctorFiltration
