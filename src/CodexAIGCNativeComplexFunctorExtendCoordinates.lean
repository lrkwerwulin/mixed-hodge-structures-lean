import CodexAIGCNativeComplexFunctorExtendNaturality

/-! Actual: the genuine extension comparison agrees with
its canonical original-degree coordinates. This proves the dictionary
rather than supplying coordinate compatibility as an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits HomologicalComplex
variable {C D : Type*} [Category C] [Category D]
  [HasZeroObject C] [HasZeroObject D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (K : HomologicalComplex C c) (e : c.Embedding c')

lemma nativeFunctorMapComplexExtendIso_coordinate (i : ι) (j : ι')
    (hi : e.f i = j) :
    (nativeFunctorMapComplexExtendIso F K e).hom.f j ≫
      (((F.mapHomologicalComplex c).obj K).extendXIso e hi).hom =
    F.map (K.extendXIso e hi).hom := by
  classical
  let h : ∃ a, e.f a = j := ⟨i, hi⟩
  have ha : Classical.choose h = i :=
    e.injective_f ((Classical.choose_spec h).trans hi.symm)
  change (if hh : ∃ a, e.f a = j then
    (F.mapIso (K.extendXIso e (Classical.choose_spec hh)) ≪≫
      eqToIso (Functor.mapHomologicalComplex_obj_X F c K (Classical.choose hh)).symm ≪≫
      (((F.mapHomologicalComplex c).obj K).extendXIso e
        (Classical.choose_spec hh)).symm)
    else (IsZero.iso
      (F.map_isZero (K.isZero_extend_X e j (fun a ha => hh ⟨a, ha⟩)))
      (((F.mapHomologicalComplex c).obj K).isZero_extend_X e j
        (fun a ha => hh ⟨a, ha⟩)))).hom ≫ _ = _
  rw [dif_pos h]
  subst j
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  simp only [Functor.mapHomologicalComplex_obj_X, eqToIso_refl, Iso.refl_hom,
    Category.id_comp, Category.assoc]
  simp [HomologicalComplex.extendXIso, HomologicalComplex.extend.XIso, eqToHom_map, eqToHom_trans]

end CodexAIGC.MixedHodge.NativeModuleSheaves
