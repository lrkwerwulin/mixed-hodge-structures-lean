import CodexAIGCResidueTateAugmentation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HomologicalComplex

namespace CodexAIGC.ResidueTateComparison
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open MixedHodge.NativeSheafCoefficients ResidueConstantDetermination ResidueTateAugmentation

variable {X Y : AnalyticManifold} {R : Type} [CommRing R]
variable (i : Y.space ⟶ X.space) (M : ModuleCat R) (r : R →+* ℂ) (m : ℕ)

abbrev push (B : Type) [CommRing B] := TopCat.Sheaf.pushforward (ModuleCat B) i

abbrev singleConstant := (HomologicalComplex.single (ModuleSheaf R Y.space) (.up ℤ) 0).obj
  (constant (Y := Y) M)

abbrev source := (CochainComplex.shiftFunctor (ModuleSheaf R X.space) (-(m : ℤ))).obj
  (directImageComplex R i (singleConstant (Y := Y) M))

abbrev targetImage := directImageComplex ℂ i (holomorphicDeRham Y)

abbrev targetShift := (CochainComplex.shiftFunctor (ModuleSheaf ℂ X.space) (-(m : ℤ))).obj
  (targetImage i)

abbrev target := (restrictComplex X.space r).obj (targetShift i m)

def sourceIso : (source i M m).X m ≅ (push i R).obj (constant (Y := Y) M) :=
  (directImageComplex R i (singleConstant (Y := Y) M)).shiftFunctorObjXIso
    (-(m : ℤ)) m 0 (by omega) ≪≫
  (push i R).mapIso (singleObjXSelf (.up ℤ) 0 (constant (Y := Y) M))

def targetIsoComplex :
    (targetShift i m).X m ≅ (push i ℂ).obj (holomorphicFormSheaf Y 0) :=
  (targetImage i).shiftFunctorObjXIso (-(m : ℤ)) m 0 (by omega) ≪≫
  (push i ℂ).mapIso (degreeZeroIso (Y := Y))

def targetIso : (target i r m).X m ≅
    (restrict X.space r).obj ((push i ℂ).obj (holomorphicFormSheaf Y 0)) :=
  (restrict X.space r).mapIso (targetIsoComplex i m)

def Law (φ : M ⟶ (ModuleCat.restrictScalars r).obj (ModuleCat.of ℂ ℂ))
    (u : source i M m ⟶ target i r m) : Prop :=
  ∀ (V : Opens X.space) (t : M),
    ( (sourceIso i M m).inv ≫ u.f m ≫ (targetIso i r m).hom).hom.app (op V)
      ((ResidueConstantDetermination.unit (Y := Y) M).app (op (Opens.comap i.hom V)) t) =
    (holomorphicSectionUnit Y 0).app (op (Opens.comap i.hom V))
      (holomorphicConstantForm Y (Opens.comap i.hom V) (φ t))

theorem exists_comparison {G : Set Y.space} (hd : Dense G)
    (refine_open : ∀ (U : Opens X.space) (O : Opens Y.space) (y : Y.space),
      y ∈ G → y ∈ O → i y ∈ U →
        ∃ W : Opens X.space, i y ∈ W ∧ W ≤ U ∧ Opens.comap i.hom W ≤ O)
    (φ : M ⟶ (ModuleCat.restrictScalars r).obj (ModuleCat.of ℂ ℂ)) :
    ∃! u : source i M m ⟶ target i r m, Law i M r m φ u := by
  let F := push i R
  let F' := push i ℂ
  let G' := restrict X.space r
  letI : F.IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) i).isRightAdjoint
  let S := source i M m
  let T := target i r m
  let eS := sourceIso i M m
  let eT := targetIso i r m
  obtain ⟨v, hv, hv0⟩ := exists_section_map (Y := Y) M r φ
  let g : F.obj (constant (Y := Y) M) ⟶ G'.obj (F'.obj (holomorphicFormSheaf Y 0)) :=
    F.map v
  let w : S.X m ⟶ T.X m := eS.hom ≫ g ≫ eT.inv
  have hS (n : ℤ) (hn : n ≠ m) : IsZero (S.X n) :=
    F.map_isZero (isZero_single_obj_X (.up ℤ) 0 (constant (Y := Y) M)
      (n + (-(m : ℤ))) (by omega))
  have hD : F'.map (degreeZeroIso (Y := Y)).inv ≫ (targetImage i).d 0 1 =
      F'.map ((degreeZeroIso (Y := Y)).inv ≫ (holomorphicDeRham Y).d 0 1) := by
    rw [Functor.map_comp]
    have h : (targetImage i).d 0 1 = F'.map ((holomorphicDeRham Y).d 0 1) :=
      CochainComplex.of_d (fun n : ℤ => F'.obj ((holomorphicDeRham Y).X n))
        (fun n : ℤ => F'.map ((holomorphicDeRham Y).d n (n+1))) (0 : ℤ)
    exact congrArg (fun d => F'.map (degreeZeroIso (Y := Y)).inv ≫ d) h
  have hg0 : g ≫ G'.map (F'.map (degreeZeroIso (Y := Y)).inv ≫ (targetImage i).d 0 1) = 0 := by
    rw [hD]
    change F.map v ≫ F.map ((restrict Y.space r).map
      ((degreeZeroIso (Y := Y)).inv ≫ (holomorphicDeRham Y).d 0 1)) = 0
    rw [← Functor.map_comp, hv0, Functor.map_zero]
  have hw : w ≫ T.d m ((m : ℤ) + 1) = 0 := by
    let a := (targetImage i).shiftFunctorObjXIso (-(m : ℤ)) m 0 (by omega)
    let b := (targetImage i).shiftFunctorObjXIso (-(m : ℤ)) ((m : ℤ) + 1) 1 (by omega)
    change (eS.hom ≫ g ≫ G'.map (F'.map (degreeZeroIso (Y := Y)).inv ≫ a.inv)) ≫
      G'.map ((targetShift i m).d m ((m : ℤ) + 1)) = 0
    simp only [Functor.map_comp, Category.assoc]
    rw [← Functor.map_comp, shift_term_inv_d (targetImage i) (-(m : ℤ))
      m ((m : ℤ) + 1) 0 1 (by omega) (by omega)]
    rw [Functor.map_units_smul]
    simp only [Linear.comp_units_smul]
    rw [Functor.map_comp, ← Category.assoc (g := G'.map ((targetImage i).d 0 1)),
      ← Functor.map_comp]
    have hz := congrArg (fun f => f ≫ G'.map b.inv) hg0
    simp only [Category.assoc, zero_comp] at hz
    rw [hz, comp_zero, smul_zero]
  obtain ⟨u, hu, huniq⟩ := from_concentrated S T m hS w hw
  have hnorm : eS.inv ≫ u.f m ≫ eT.hom = g := by
    rw [hu]
    simp [w, Category.assoc]
  refine ⟨u, ?_, ?_⟩
  · intro V t
    change (eS.inv ≫ u.f m ≫ eT.hom).hom.app (op V) _ = _
    rw [hnorm]
    exact hv (Opens.comap i.hom V) t
  · intro u' hu'
    let E := G'.mapIso (F'.mapIso (formIso Y))
    let a := eS.inv ≫ u'.f m ≫ eT.hom
    have ha : a = g := by
      apply (cancel_mono E.hom).mp
      apply ResidueConstantDetermination.ext i M r hd refine_open
      intro V t
      have ht := hu' V t
      change a.hom.app (op V) _ = _ at ht
      have ht' := ht.trans (hv (Opens.comap i.hom V) t).symm
      exact congrArg (fun y => E.hom.hom.app (op V) y) ht'
    apply huniq
    apply (cancel_epi eS.inv).mp
    apply (cancel_mono eT.hom).mp
    simpa only [Category.assoc, hu] using ha.trans hnorm.symm

end CodexAIGC.ResidueTateComparison

#print axioms CodexAIGC.ResidueTateComparison.exists_comparison
