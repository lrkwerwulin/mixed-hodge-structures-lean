import CodexAIGCNativeComplexFunctorExtendIso

/-! Normalized zero-extension of a map into a mapped complex.
The inverse-component/map formulas follow the exact CP255 source
helpers/CodexAIGCExtendToFunctorMap.lean; the hom-component formula
records the other direction of that same selected comparison. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.RingExtendToFunctorMap
open CodexAIGC.MixedHodge.NativeModuleSheaves
variable {C D : Type*} [Category C] [Category D]
  [HasZeroObject C] [HasZeroObject D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (L : HomologicalComplex C c) (e : c.Embedding c')

private def component (j : ι') :
    F.obj ((L.extend e).X j) ≅ (((F.mapHomologicalComplex c).obj L).extend e).X j := by
  classical
  exact if h : ∃ i, e.f i = j then
    F.mapIso (L.extendXIso e (Classical.choose_spec h)) ≪≫
      eqToIso (Functor.mapHomologicalComplex_obj_X F c L (Classical.choose h)).symm ≪≫
      (((F.mapHomologicalComplex c).obj L).extendXIso e (Classical.choose_spec h)).symm
  else IsZero.iso
    (F.map_isZero (L.isZero_extend_X e j (fun i hi => h ⟨i, hi⟩)))
    (((F.mapHomologicalComplex c).obj L).isZero_extend_X e j (fun i hi => h ⟨i, hi⟩))

private theorem comparison_inv_of_eq {i j : ι} (h : e.f j = e.f i) (hj : j = i) :
    (F.mapIso (L.extendXIso e h) ≪≫
      eqToIso (Functor.mapHomologicalComplex_obj_X F c L j).symm ≪≫
      (((F.mapHomologicalComplex c).obj L).extendXIso e h).symm).inv =
    (((F.mapHomologicalComplex c).obj L).extendXIso e rfl).hom ≫
      F.map (L.extendXIso e rfl).inv := by
  subst j
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
    eqToIso_refl, Iso.refl_inv, Category.comp_id]
  exact congrArg (fun t => t ≫ F.map (L.extendXIso e h).inv)
    (Category.comp_id (((F.mapHomologicalComplex c).obj L).extendXIso e h).hom)

theorem comparison_inv_f (i : ι) :
    (nativeFunctorMapComplexExtendIso F L e).inv.f (e.f i) =
      (((F.mapHomologicalComplex c).obj L).extendXIso e rfl).hom ≫
        F.map (L.extendXIso e rfl).inv := by
  classical
  change (component F L e (e.f i)).inv = _
  have h : ∃ j, e.f j = e.f i := ⟨i, rfl⟩
  dsimp only [component]
  rw [dif_pos h]
  have hi : Classical.choose h = i := e.injective_f (Classical.choose_spec h)
  exact comparison_inv_of_eq F L e (Classical.choose_spec h) hi

private theorem comparison_hom_of_eq {i j : ι} (h : e.f j = e.f i) (hj : j = i) :
    (F.mapIso (L.extendXIso e h) ≪≫
      eqToIso (Functor.mapHomologicalComplex_obj_X F c L j).symm ≪≫
      (((F.mapHomologicalComplex c).obj L).extendXIso e h).symm).hom =
    F.map (L.extendXIso e rfl).hom ≫
      (((F.mapHomologicalComplex c).obj L).extendXIso e rfl).inv := by
  subst j
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]

theorem comparison_hom_f (i : ι) :
    (nativeFunctorMapComplexExtendIso F L e).hom.f (e.f i) =
      F.map (L.extendXIso e rfl).hom ≫
        (((F.mapHomologicalComplex c).obj L).extendXIso e rfl).inv := by
  classical
  change (component F L e (e.f i)).hom = _
  have h : ∃ j, e.f j = e.f i := ⟨i, rfl⟩
  dsimp only [component]
  rw [dif_pos h]
  have hi : Classical.choose h = i := e.injective_f (Classical.choose_spec h)
  exact comparison_hom_of_eq F L e (Classical.choose_spec h) hi

def map {K : HomologicalComplex D c} (a : K ⟶ (F.mapHomologicalComplex c).obj L) :
    K.extend e ⟶ (F.mapHomologicalComplex c').obj (L.extend e) :=
  extendMap a e ≫ (nativeFunctorMapComplexExtendIso F L e).inv

theorem map_f {K : HomologicalComplex D c}
    (a : K ⟶ (F.mapHomologicalComplex c).obj L) (i : ι) :
    (map F L e a).f (e.f i) =
      (K.extendXIso e rfl).hom ≫ a.f i ≫ F.map (L.extendXIso e rfl).inv := by
  simp only [map, comp_f, extendMap_f _ _ rfl, comparison_inv_f,
    Category.assoc, Iso.inv_hom_id_assoc]

end CodexAIGC.RingExtendToFunctorMap

#print axioms CodexAIGC.RingExtendToFunctorMap.comparison_inv_f
#print axioms CodexAIGC.RingExtendToFunctorMap.comparison_hom_f
#print axioms CodexAIGC.RingExtendToFunctorMap.map
#print axioms CodexAIGC.RingExtendToFunctorMap.map_f
