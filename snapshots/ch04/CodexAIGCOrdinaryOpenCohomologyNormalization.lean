import CodexAIGCOpenCochainUnit
import CodexAIGCDerivedEvaluationHomology

/-! Restriction to the actual open preimage and the evaluation of the
injective direct image use the same top-open cohomology comparison. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.OrdinaryOpenCohomologyNormalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.NativeSheafCoefficients MixedHodge.PetersSteenbrink.Ch04

variable (R : Type) [CommRing R]

local instance (T : TopCat) : (wholeSections T R).PreservesZeroMorphisms := by
  letI : (nativeGlobalSections R T).Additive := by
    unfold nativeGlobalSections
    exact Functor.additive_of_preserves_binary_products _
  exact Functor.preservesZeroMorphisms_of_iso (globalSectionsWholeIso T R)

theorem restriction {S : TopCat} (O : Opens S) (n : ℤ) :
    ordinaryContinuousPullback R O.inclusion' n ≫ (ordinaryOpenInjectiveCohomologyIso R S O n).hom =
      (nativeHypercohomologyComputedIso R S (constantPlus R S) n).hom ≫
        homologyMap (OpenCochainUnit.sections R O (nativePlusInjectiveComplex R S (constantPlus R S))) n := by
  let j : TopCat.of O ⟶ S := O.inclusion'
  let C := constantPlus R S
  let D := constantPlus R (TopCat.of O)
  let I := nativePlusInjectiveComplex R S C
  let a := injectiveAugmentation R S C
  let CI : CochainComplex.Plus (ModuleSheaf R S) :=
    ⟨I, ⟨nativePlusLowerBound R S C - 1, inferInstance⟩⟩
  let DJ := openInjectiveConstantPlus R S O
  let u : C ⟶ CI := ⟨a⟩
  let v : D ⟶ DJ := ⟨openInjectiveConstantAugmentation R S O⟩
  let g := OpenCochainUnit.map R O I
  let k := constantToDerivedDirectImage R j
  letI : CI.obj.IsKInjective := by change I.IsKInjective; infer_instance
  letI : DJ.obj.IsKInjective := openInjectiveConstant_isKInjective R S O
  letI : QuasiIso u.hom := by change QuasiIso a; dsimp [a, injectiveAugmentation]; infer_instance
  letI : QuasiIso v.hom := openInjectiveConstantAugmentation_quasiIso R S O
  letI (i : ℤ) : Injective (DJ.obj.X i) := by
    change Injective ((TopCat.Sheaf.pullback (ModuleCat R) O.inclusion').obj (I.X i))
    letI : Injective (I.X i) := by unfold I; infer_instance
    exact OpenRestrictionInjective.pullback_injective R O _
  have hs : k.hom ≫ (DirectImageAlternativeReplacement.targetArrow R j D DJ v).hom = u.hom ≫ g := by
    have h := DirectImageConstantReplacement.square R j DJ v
    change k.hom ≫ (DirectImageAlternativeReplacement.targetArrow R j D DJ v).hom =
      Classical.choose (exists_constantDirectImageComplex R j) ≫
        directImageComplexMap R j (constantPullbackUnitComplex R j ≫ inverseImageComplexMap R j a) at h
    rw [h, DirectImageComposition.map_comp, ← Category.assoc,
      ← OpenCochainUnit.constant_square, ← OpenCochainUnit.naturality] <;> rfl
  have h := DirectImageAlternativeReplacement.formula R j C D CI DJ u v k g hs n
  have hΓ := congrArg (fun p => homologyMap p n)
    (OpenCochainUnit.sections_square R O I)
  have he := congrArg (fun p => p ≫ homologyMap (openGlobalComplexIso R O I).hom n) h
  simp only [homologyMap_comp] at hΓ
  have hΓ' :
      homologyMap (((nativeGlobalSections R S).mapHomologicalComplex (.up ℤ)).map g) n ≫
        homologyMap (globalPushforwardComplexIso R j DJ.obj).hom n ≫
        homologyMap (openGlobalComplexIso R O I).hom n =
      homologyMap (OpenCochainUnit.sections R O I) n := hΓ
  simp only [Category.assoc] at he
  rw [hΓ'] at he
  have hself : nativeHypercohomologyAnyReplacementIso R S C I a n =
      nativeHypercohomologyComputedIso R S C n := by
    dsimp only [nativeHypercohomologyAnyReplacementIso, nativeHypercohomologyComputedIso, a, injectiveAugmentation, I]
    rw [nativeAnyReplacementIso_self]
    rfl
  simp only [ordinaryContinuousPullback, Category.assoc] at he ⊢
  rw [hself] at he
  simp only [ordinaryOpenInjectiveCohomologyIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  first | exact he | with_unfolding_all exact he

private theorem restrict_top {S : TopCat} (O : Opens S) (e : O = ⊤) (A : TopCat.Presheaf (ModuleCat R) S) :
    eqToHom (congrArg (fun W => A.obj (op W)) e) ≫
      A.map (homOfLE (show O ≤ ⊤ from le_top)).op = 𝟙 _ := by
  subst O
  have h : homOfLE (show (⊤ : Opens S) ≤ ⊤ from le_top) = 𝟙 (⊤ : Opens S) :=
    Subsingleton.elim _ _
  rw [h]
  simp

theorem directImageTop {S T : TopCat} (f : S ⟶ T) (n : ℤ) :
    letI : (derivedDirectImagePlus R f (constantPlus R S)).obj.IsKInjective :=
      derivedDirectImage_isKInjective R f (constantPlus R S)
    (derivedDirectImageHyperIso R f (constantPlus R S) n).hom ≫
      ordinaryContinuousPullback R (Opens.comap f.hom (⊤ : Opens T)).inclusion' n ≫
      (localDirectImageInjectiveIso R f ⊤ n).hom =
    (DerivedEvaluationHomology.computedIso R T (derivedDirectImagePlus R f (constantPlus R S))
      (derivedDirectImagePlus R f (constantPlus R S)).obj (𝟙 _) n).hom := by
  let C := constantPlus R S
  let I := nativePlusInjectiveComplex R S C
  let D := derivedDirectImagePlus R f C
  letI : D.obj.IsKInjective := derivedDirectImage_isKInjective R f C
  let F := homologyFunctor (ModuleCat R) (.up ℤ) n
  let O := Opens.comap f.hom (⊤ : Opens T)
  let s := openGlobalComplexIso R O I
  let b := globalPushforwardComplexIso R f I
  let a := evaluateDirectImageComplexIso R f (⊤ : Opens T)
  let e := (NatIso.mapHomologicalComplex (globalSectionsWholeIso T R) (.up ℤ)).app D.obj
  have he : b.hom ≫ OpenCochainUnit.sections R O I ≫ a.inv = e.hom := by
    apply HomologicalComplex.hom_ext
    intro k
    let B := I.X k
    let U : ModuleSheaf R T := (TopCat.Sheaf.pushforward (ModuleCat R) f).obj B
    let t := globalSectionsWholeIso S R
    let t' := globalSectionsWholeIso T R
    let o : O = ⊤ := by ext x; simp [O]
    change (t'.hom.app U ≫ eqToHom (congrArg (fun W => B.obj.obj (op W)) o) ≫ t.inv.app B) ≫
      (t.hom.app B ≫ B.obj.map (homOfLE (show O ≤ ⊤ from le_top)).op) ≫ 𝟙 _ =
        t'.hom.app U
    simp only [Category.assoc, Category.comp_id, Iso.inv_hom_id_app_assoc]
    rw [restrict_top R O o B.obj]
    exact Category.comp_id (t'.hom.app U)
  have hm := congrArg F.map he
  simp only [Functor.map_comp] at hm
  unfold localDirectImageInjectiveIso
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
  rw [← Category.assoc (ordinaryContinuousPullback R O.inclusion' n), restriction]
  simp only [derivedDirectImageHyperIso, DerivedEvaluationHomology.computedIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id_assoc]
  let w := (nativeHypercohomologyAnyReplacementIso R T D D.obj (𝟙 _) n).hom
  have hs := congrArg (fun u => w ≫ u) hm
  first | exact hs | with_unfolding_all exact hs

end CodexAIGC.OrdinaryOpenCohomologyNormalization

#print axioms CodexAIGC.OrdinaryOpenCohomologyNormalization.restriction
#print axioms CodexAIGC.OrdinaryOpenCohomologyNormalization.directImageTop
