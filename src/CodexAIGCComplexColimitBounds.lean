import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Subobject.Limits

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.ComplexColimitBounds

theorem bounded {A : Type*} [Category A] [Abelian A] [HasColimitsOfShape ℕ A]
    (F : ℕ ⥤ CochainComplex A ℤ) (n : ℤ)
    (h : ∀ p, (F.obj p).IsStrictlyGE n) : (colimit F).IsStrictlyGE n := by
  apply (CochainComplex.isStrictlyGE_iff _ _).2
  intro i hi
  let E := HomologicalComplex.eval A (.up ℤ) i
  exact (isColimitOfPreserves E (colimit.isColimit F)).isZero_pt
    ((F ⋙ E).isZero (fun p => by
      letI := h p
      exact (F.obj p).isZero_of_isStrictlyGE n i hi))

theorem image_filtration_monotone {A : Type*} [Category A] [Abelian A]
    [HasColimitsOfShape ℕ A] (F : ℕ ⥤ A) :
    Monotone (fun m : ℤ => if m < 0 then imageSubobject (0 : colimit F ⟶ colimit F)
      else imageSubobject (colimit.ι F m.toNat)) := by
  intro a b hab
  by_cases ha : a < 0
  · simp only [if_pos ha, imageSubobject_zero]
    exact bot_le
  · have hb : ¬ b < 0 := by omega
    simp only [if_neg ha, if_neg hb]
    have hn : a.toNat ≤ b.toNat := Int.toNat_le_toNat hab
    have he : F.map (homOfLE hn) ≫ colimit.ι F b.toNat = colimit.ι F a.toNat :=
      colimit.w F (homOfLE hn)
    exact (congrArg (fun u => imageSubobject u) he).symm.le.trans
      (imageSubobject_comp_le _ _)

end CodexAIGC.ComplexColimitBounds
