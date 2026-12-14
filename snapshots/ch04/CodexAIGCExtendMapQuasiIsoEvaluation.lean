import CodexAIGCExtendToFunctorMap
import Mathlib.Algebra.Homology.QuasiIso

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.ExtendMapQuasiIsoEvaluation

open MixedHodge.NativeModuleSheaves

universe u v w z

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{z} D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (e : c.Embedding c')
  {K L : HomologicalComplex C c} (u : K ⟶ L)

private theorem comm :
    extendMap ((F.mapHomologicalComplex c).map u) e ≫ (nativeFunctorMapComplexExtendIso F L e).inv =
      (nativeFunctorMapComplexExtendIso F K e).inv ≫
        (F.mapHomologicalComplex c').map (extendMap u e) := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : ∃ i, e.f i = n
  · obtain ⟨i,rfl⟩ := hn
    simp only [comp_f, extendMap_f _ _ rfl, ExtendToFunctorMap.comparison_inv_f,
      Functor.mapHomologicalComplex_map_f, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
  · exact (((F.mapHomologicalComplex c).obj K).isZero_extend_X e n
      (fun i hi => hn ⟨i,hi⟩)).eq_of_src _ _

/-- If application of a zero-preserving functor makes the nonnegative
map a quasi-isomorphism, it does so after extension by zero as well. -/
theorem quasiIso [e.IsRelIff]
    (h : QuasiIso ((F.mapHomologicalComplex c).map u)) :
    QuasiIso ((F.mapHomologicalComplex c').map (extendMap u e)) := by
  letI : QuasiIso ((F.mapHomologicalComplex c).map u) := h
  haveI : QuasiIso ((nativeFunctorMapComplexExtendIso F K e).inv ≫
      (F.mapHomologicalComplex c').map (extendMap u e)) := by
    rw [← comm F e u]
    infer_instance
  exact quasiIso_of_comp_left (nativeFunctorMapComplexExtendIso F K e).inv _

#print axioms quasiIso

end CodexAIGC.ExtendMapQuasiIsoEvaluation
