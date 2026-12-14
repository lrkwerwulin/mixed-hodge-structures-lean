import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! Prepared and unverified: extension by zero along an actual embedding
of complex shapes is an exact functor. Evaluation inside the image has a
canonical natural iso; evaluation outside the image is the zero object. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.ExactFunctorFiltrations
variable {C ι ι' : Type*} [Category* C] [Abelian C]
  {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')

def embeddingExtendEvaluationIso (i : ι) (i' : ι') (h : e.f i=i') :
    e.extendFunctor C ⋙ HomologicalComplex.eval C c' i' ≅
      HomologicalComplex.eval C c i :=
  NatIso.ofComponents (fun K => K.extendXIso e h) (by
    intro K L f
    change (extendMap f e).f i' ≫ (L.extendXIso e h).hom =
      (K.extendXIso e h).hom ≫ f.f i
    rw [extendMap_f f e h]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

instance embeddingExtend_preservesHomology : (e.extendFunctor C).PreservesHomology := by
  classical
  apply ((e.extendFunctor C).exact_tfae.out 1 2).mp
  intro S hS
  apply HomologicalComplex.exact_of_degreewise_exact
  intro i'
  by_cases hi' : ∃ i, e.f i=i'
  · obtain ⟨i, hi⟩ := hi'
    change (S.map (e.extendFunctor C ⋙ HomologicalComplex.eval C c' i')).Exact
    exact (ShortComplex.exact_iff_of_iso
      (ShortComplex.mapNatIso S (embeddingExtendEvaluationIso e i i' hi))).2
        (hS.map (HomologicalComplex.eval C c i))
  · exact ShortComplex.exact_of_isZero_X₂ _
      (isZero_extend_X S.X₂ e i' (fun i hi => hi' ⟨i, hi⟩))

end CodexAIGC.MixedHodge.ExactFunctorFiltrations
