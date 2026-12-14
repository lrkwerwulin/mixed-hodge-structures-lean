import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Additive
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-! Genuine zero extension commutes with a zero-preserving
functor, by component isomorphisms and the actual extension differentials. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
variable {C D : Type*} [Category C] [Category D]
  [HasZeroObject C] [HasZeroObject D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (K : HomologicalComplex C c) (e : c.Embedding c')

private def nativeFunctorExtendComponentIso (j : ι') :
    ((F.mapHomologicalComplex c').obj (K.extend e)).X j ≅
      (((F.mapHomologicalComplex c).obj K).extend e).X j := by
  change F.obj ((K.extend e).X j) ≅
    (((F.mapHomologicalComplex c).obj K).extend e).X j
  classical
  exact if h : ∃ i, e.f i = j then
    F.mapIso (K.extendXIso e (Classical.choose_spec h)) ≪≫
      eqToIso (CategoryTheory.Functor.mapHomologicalComplex_obj_X
        F c K (Classical.choose h)).symm ≪≫
      (((F.mapHomologicalComplex c).obj K).extendXIso e (Classical.choose_spec h)).symm
  else IsZero.iso
    (F.map_isZero (K.isZero_extend_X e j (fun i hi => h ⟨i, hi⟩)))
    (((F.mapHomologicalComplex c).obj K).isZero_extend_X e j
      (fun i hi => h ⟨i, hi⟩))

/-- True cochain isomorphism, including the differential squares. -/
def nativeFunctorMapComplexExtendIso :
    (F.mapHomologicalComplex c').obj (K.extend e) ≅
      ((F.mapHomologicalComplex c).obj K).extend e := by
  classical
  refine HomologicalComplex.Hom.isoOfComponents (nativeFunctorExtendComponentIso F K e) ?_
  intro i j _
  by_cases hi : ∃ a, e.f a = i
  · by_cases hj : ∃ b, e.f b = j
    · dsimp only [nativeFunctorExtendComponentIso]
      rw [dif_pos hi, dif_pos hj]
      simp only [CategoryTheory.Functor.mapHomologicalComplex_obj_d]
      rw [K.extend_d_eq e (Classical.choose_spec hi) (Classical.choose_spec hj),
        HomologicalComplex.extend_d_eq _ e (Classical.choose_spec hi) (Classical.choose_spec hj)]
      dsimp only [CategoryTheory.Functor.mapHomologicalComplex]
      simp only [id_eq, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
        eqToIso_refl,
        Iso.refl_hom, Category.id_comp,
        CategoryTheory.Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc (F.map (K.extendXIso e (Classical.choose_spec hj)).inv)
        (F.map (K.extendXIso e (Classical.choose_spec hj)).hom)]
      rw [← F.map_comp, Iso.inv_hom_id, F.map_id, Category.id_comp]
    · exact (((F.mapHomologicalComplex c).obj K).isZero_extend_X e j
        (fun b hb => hj ⟨b, hb⟩)).eq_of_tgt _ _
  · exact (F.map_isZero (K.isZero_extend_X e i
      (fun a ha => hi ⟨a, ha⟩))).eq_of_src _ _

end CodexAIGC.MixedHodge.NativeModuleSheaves
