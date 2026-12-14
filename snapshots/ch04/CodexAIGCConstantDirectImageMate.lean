import CodexAIGCProperFiberOrdinary
import CodexAIGCPetersSteenbrinkCh04TopologicalCohomologyCore

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.ProperBaseChange

variable (R : Type) [CommRing R] {S T : TopCat}

abbrev sheafAdjunction (f : S ⟶ T) :=
  TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f

/-- The right adjoint mate for the chapter's native inverse- and direct-image
complexes, evaluated in each degree. -/
def directImageMate (f : S ⟶ T)
    {C : CochainComplex (ModuleSheaf R T) ℤ} {D : CochainComplex (ModuleSheaf R S) ℤ}
    (a : inverseImageComplex R f C ⟶ D) : C ⟶ directImageComplex R f D :=
  CochainComplex.ofHom (fun i => (sheafAdjunction R f).homEquiv (C.X i) (D.X i) (a.f i))
    (by
      intro i
      have ha := (a.comm i (i+1)).symm
      simp only [inverseImageComplex, CochainComplex.of_d] at ha
      simpa only [directImageComplex, CochainComplex.of_d] using
        ((sheafAdjunction R f).homEquiv_naturality_left_square (C.d i (i+1))
          (a.f (i+1)) (a.f i) (D.d i (i+1)) ha).symm)

@[reassoc]
theorem directImageMate_f (f : S ⟶ T)
    {C : CochainComplex (ModuleSheaf R T) ℤ} {D : CochainComplex (ModuleSheaf R S) ℤ}
    (a : inverseImageComplex R f C ⟶ D) (i : ℤ) :
    (directImageMate R f a).f i = (sheafAdjunction R f).unit.app (C.X i) ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) f).map (a.f i) :=
  (sheafAdjunction R f).homEquiv_unit (C.X i) (D.X i) (a.f i)

private theorem constantImageUnit_factor (f : S ⟶ T) :
    constantDirectImageUnit R f ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) f).map (constantPullbackIso R f).inv =
        (sheafAdjunction R f).unit.app (constantSheaf R T) := by
  let P := TopCat.Sheaf.pushforward (ModuleCat R) f
  let e := sheafAdjunction R f
  let v := constantPullbackIso R f
  have h : e.unit.app (constantSheaf R T) ≫ P.map v.hom = constantDirectImageUnit R f := by
    exact (e.homEquiv_unit _ _ v.hom).symm.trans
      ((e.homEquiv _ _).apply_symm_apply (constantDirectImageUnit R f))
  rw [← h, Category.assoc, ← P.map_comp, Iso.hom_inv_id, P.map_id]
  exact Category.comp_id _

/-- The normalized constant unit and the normalized inverse-image comparison
are mates for the original adjunction. -/
theorem constantComplexUnit_factor (f : S ⟶ T) (i : ℤ) :
    (Classical.choose (exists_constantDirectImageComplex R f)).f i ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) f).map ((constantPullbackUnitComplex R f).f i) =
        (sheafAdjunction R f).unit.app ((constantComplex R T).X i) := by
  by_cases hi : i = 0
  · subst i
    let P := TopCat.Sheaf.pushforward (ModuleCat R) f
    let F := TopCat.Sheaf.pullback (ModuleCat R) f
    let e := sheafAdjunction R f
    let a := singleObjXSelf (.up ℤ) 0 (constantSheaf R T)
    let b := singleObjXSelf (.up ℤ) 0 (constantSheaf R S)
    rw [(Classical.choose_spec (exists_constantDirectImageComplex R f)).1]
    have hu := (Classical.choose_spec (exists_constantPullbackUnitComplex R f)).1
    change (constantPullbackUnitComplex R f).f 0 = _ at hu
    rw [hu]
    change (a.hom ≫ constantDirectImageUnit R f ≫ P.map b.inv) ≫
      P.map (b.hom ≫ (constantPullbackIso R f).inv ≫ F.map a.inv) =
        e.unit.app ((constantComplex R T).X 0)
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% (show P.map b.inv ≫ P.map b.hom = 𝟙 _ by
          rw [← P.map_comp, Iso.inv_hom_id, P.map_id])]
    rw [reassoc_of% (constantImageUnit_factor R f)]
    have hn : e.unit.app (constantSheaf R T) ≫ P.map (F.map a.inv) =
        a.inv ≫ e.unit.app ((constantComplex R T).X 0) :=
      (e.unit.naturality a.inv).symm
    refine (congrArg (fun t => a.hom ≫ t) hn).trans ?_
    rw [← Category.assoc, Iso.hom_inv_id]
    exact Category.id_comp _
  · exact (isZero_single_obj_X (.up ℤ) 0 (constantSheaf R T) i hi).eq_of_src _ _

/-- The map to a direct image obtained by taking the mate of a pullback
augmentation carries the normalized constant-sheaf map. -/
theorem directImageMate_constant (f : S ⟶ T)
    {I : CochainComplex (ModuleSheaf R T) ℤ} {D : CochainComplex (ModuleSheaf R S) ℤ}
    (a : constantComplex R T ⟶ I) (b : inverseImageComplex R f I ⟶ D) :
    a ≫ directImageMate R f b =
      Classical.choose (exists_constantDirectImageComplex R f) ≫
        directImageComplexMap R f
          (constantPullbackUnitComplex R f ≫ inverseImageComplexMap R f a ≫ b) := by
  apply HomologicalComplex.hom_ext
  intro i
  let F := TopCat.Sheaf.pullback (ModuleCat R) f
  let P := TopCat.Sheaf.pushforward (ModuleCat R) f
  let e := sheafAdjunction R f
  rw [HomologicalComplex.comp_f, directImageMate_f]
  change a.f i ≫ e.unit.app (I.X i) ≫ P.map (b.f i) =
    (Classical.choose (exists_constantDirectImageComplex R f)).f i ≫
      P.map ((constantPullbackUnitComplex R f).f i ≫ F.map (a.f i) ≫ b.f i)
  simp only [Functor.map_comp]
  rw [reassoc_of% (constantComplexUnit_factor R f)]
  have hn : a.f i ≫ e.unit.app (I.X i) =
      e.unit.app ((constantComplex R T).X i) ≫ P.map (F.map (a.f i)) :=
    e.unit.naturality (a.f i)
  exact (reassoc_of% hn) (P.map (b.f i))

#print axioms directImageMate
#print axioms constantComplexUnit_factor
#print axioms directImageMate_constant

end CodexAIGC.ProperBaseChange
