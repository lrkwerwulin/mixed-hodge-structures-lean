import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Limits.Shapes.Products

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits

namespace CodexAIGC.ResidueDegreewiseProduct

variable {C : Type*} [Category C] [HasZeroMorphisms C]
  {ι : Type*} [HasLimitsOfShape (Discrete ι) C]
  {A : CochainComplex C ℤ} {B : ι → CochainComplex C ℤ} (π : ∀ i, A ⟶ B i)

def isLimit (h : ∀ n, IsIso (Pi.lift (fun i => (π i).f n))) : IsLimit (Fan.mk A π) := by
  apply HomologicalComplex.isLimitOfEval
  intro n
  let P (i : ι) := (B i).X n
  let projection : (i : ι) → A.X n ⟶ P i := fun i => (π i).f n
  let e := Pi.lift projection
  letI : IsIso e := h n
  refine { lift := fun s => Pi.lift (fun i => s.π.app ⟨i⟩) ≫ inv e
           fac := ?_
           uniq := ?_ }
  · intro s i
    change (Pi.lift (fun j => s.π.app ⟨j⟩) ≫ inv e) ≫ projection i.as = s.π.app i
    rw [← Pi.lift_π projection i.as, Category.assoc, ← Category.assoc (inv e), IsIso.inv_hom_id,
      Category.id_comp]
    exact Pi.lift_π (fun j : ι => (show s.pt ⟶ P j from s.π.app ⟨j⟩)) i.as
  · intro s m hm
    change m = Pi.lift (fun j => s.π.app ⟨j⟩) ≫ inv e
    apply (cancel_mono e).1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, Pi.lift_π]
    exact (hm ⟨i⟩).trans (Pi.lift_π (fun j : ι => (show s.pt ⟶ P j from s.π.app ⟨j⟩)) i).symm

theorem existsUnique_lift {L : CochainComplex C ℤ}
    (h : ∀ n, IsIso (Pi.lift (fun i => (π i).f n))) (f : ∀ i, L ⟶ B i) :
    ∃! g : L ⟶ A, ∀ i, g ≫ π i = f i := by
  let cone := Fan.mk L f
  let prod := isLimit π h
  refine ⟨prod.lift cone, fun i => prod.fac cone ⟨i⟩, ?_⟩
  intro g hg
  exact prod.uniq cone g (fun i => hg i.as)

end CodexAIGC.ResidueDegreewiseProduct
