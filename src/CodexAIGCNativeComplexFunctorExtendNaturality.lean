import CodexAIGCNativeComplexFunctorExtendIso

/-! Prepared, unverified: the existing actual zero-extension comparison
is natural for genuine maps of complexes. This supplies the missing arrow
coherence for the object/complex derived-global-sections dictionary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits HomologicalComplex
variable {C D : Type*} [Category C] [Category D]
  [HasZeroObject C] [HasZeroObject D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (e : c.Embedding c')

private def nativeFunctorExtendNaturalityComponentIso
    (K : HomologicalComplex C c) (j : ι') :
    F.obj ((K.extend e).X j) ≅ (((F.mapHomologicalComplex c).obj K).extend e).X j := by
  classical
  exact if h : ∃ i, e.f i = j then
    F.mapIso (K.extendXIso e (Classical.choose_spec h)) ≪≫
      eqToIso (Functor.mapHomologicalComplex_obj_X F c K (Classical.choose h)).symm ≪≫
      (((F.mapHomologicalComplex c).obj K).extendXIso e (Classical.choose_spec h)).symm
  else IsZero.iso
    (F.map_isZero (K.isZero_extend_X e j (fun i hi => h ⟨i, hi⟩)))
    (((F.mapHomologicalComplex c).obj K).isZero_extend_X e j (fun i hi => h ⟨i, hi⟩))
lemma nativeFunctorMapComplexExtendIso_naturality
    {K L : HomologicalComplex C c} (φ : K ⟶ L) :
    (F.mapHomologicalComplex c').map (extendMap φ e) ≫
      (nativeFunctorMapComplexExtendIso F L e).hom =
    (nativeFunctorMapComplexExtendIso F K e).hom ≫
      extendMap ((F.mapHomologicalComplex c).map φ) e := by
  classical
  ext j
  by_cases hj : ∃ i, e.f i = j
  · let a := Classical.choose hj
    have ha : e.f a = j := Classical.choose_spec hj
    change F.map ((extendMap φ e).f j) ≫
        (nativeFunctorExtendNaturalityComponentIso F e L j).hom =
      (nativeFunctorExtendNaturalityComponentIso F e K j).hom ≫
        (extendMap ((F.mapHomologicalComplex c).map φ) e).f j
    dsimp only [nativeFunctorExtendNaturalityComponentIso]
    rw [dif_pos hj, dif_pos hj]
    rw [extendMap_f φ e ha, extendMap_f ((F.mapHomologicalComplex c).map φ) e ha]
    dsimp only [Functor.mapHomologicalComplex]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      eqToIso_refl, Iso.refl_hom, Category.id_comp,
      Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (F.map (L.extendXIso e ha).inv)
      (F.map (L.extendXIso e ha).hom)]
    rw [← F.map_comp, Iso.inv_hom_id, F.map_id, Category.id_comp]
  · exact (((F.mapHomologicalComplex c).obj L).isZero_extend_X e j
      (fun i hi => hj ⟨i, hi⟩)).eq_of_tgt _ _

end CodexAIGC.MixedHodge.NativeModuleSheaves
