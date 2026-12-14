import CodexAIGCCh04ModuleSheafStalk
import CodexAIGCPetersSteenbrinkCh04DerivedCohomology
import CodexAIGCPetersSteenbrinkCh04Sec03Foundations
import CodexAIGCSingleDegreeChainMap
import CodexAIGCDirectImageIdentity
import CodexAIGCKInjectiveLift
import CodexAIGCDirectImageComposition
import CodexAIGCDirectImageRepresentative
import CodexAIGCNormalizedConstantComposition
import CodexAIGCSheafPullbackStalk
import CodexAIGCOpenSectionsComparison
import CodexAIGCOpenRestrictionInjective
import CodexAIGCInverseImageHomology
import CodexAIGCReflectorCokernelComparison
import CodexAIGCCokernelIsoPresentation
import CodexAIGCDirectImageAlternativeReplacement
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.LocalDirectImageModel
open MixedHodge MixedHodge.PetersSteenbrink.Ch04
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData MixedHodge.NativeSheafCoefficients

private theorem exists_constantDirectImageUnit (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) :
    ∃! u : constantSheaf R T ⟶
      (TopCat.Sheaf.pushforward (ModuleCat R) f).obj (constantSheaf R S),
      ∀ (V : Opens T) (r : R),
        (u.hom.app (op V)).hom (((constantSectionUnit R T).app (op V)).hom r) =
          (((constantSectionUnit R S).app
            (op (Opens.comap f.hom V))).hom r) := by
  let B := (TopCat.Sheaf.pushforward (ModuleCat R) f).obj (constantSheaf R S)
  let v : (Functor.const (Opens T)ᵒᵖ).obj (ModuleCat.of R R) ⟶ B.obj :=
    Functor.whiskerLeft (Opens.map f).op (constantSectionUnit R S)
  let E := (sheafificationAdjunction (Opens.grothendieckTopology T)
    (ModuleCat R)).homEquiv ((Functor.const (Opens T)ᵒᵖ).obj (ModuleCat.of R R)) B
  refine ⟨E.symm v, ?_, ?_⟩
  · intro V r
    have h := E.apply_symm_apply v
    rw [Adjunction.homEquiv_unit] at h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op V)) r
  · intro u hu
    apply E.injective
    rw [E.apply_symm_apply]
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    exact hu V.unop r

private def constantDirectImageUnit (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T) :=
  Classical.choose (exists_constantDirectImageUnit R f)

private theorem exists_constantDirectImageComplex (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) :
    ∃! u : constantComplex R T ⟶ directImageComplex R f (constantComplex R S),
      u.f 0 =
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf R T)).hom ≫
        constantDirectImageUnit R f ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf R S)).inv :=
  by
    let F : ModuleSheaf R S ⥤ ModuleSheaf R T := TopCat.Sheaf.pushforward (ModuleCat R) f
    letI : F.IsRightAdjoint :=
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isRightAdjoint
    let C : CochainComplex (ModuleSheaf R T) ℤ := directImageComplex R f (constantComplex R S)
    letI : CochainComplex.IsStrictlyLE C 0 := by
      refine (CochainComplex.isStrictlyLE_iff C 0).2 ?_
      intro i hi
      exact F.map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0
        (constantSheaf R S) i (by omega))
    exact CodexAIGC.SingleDegreeChainMap.exists_map (constantSheaf R T) C
      ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf R T)).hom ≫
        constantDirectImageUnit R f ≫
          F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf R S)).inv)

private def constantToDerivedDirectImage (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) :
    constantPlus R T ⟶ derivedDirectImagePlus R f (constantPlus R S) :=
  ⟨Classical.choose (exists_constantDirectImageComplex R f) ≫
    directImageToDerived R f (constantPlus R S)⟩

private def ordinaryContinuousPullback (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) (k : ℤ) :
    ordinaryCohomology R T k ⟶ ordinaryCohomology R S k :=
  (hypercohomologyComparisonFunctor T R k).map (constantToDerivedDirectImage R f) ≫
    (derivedDirectImageHyperIso R f (constantPlus R S) k).hom

private theorem ordinaryContinuousPullback_id (R : Type) [CommRing R] (T : TopCat) (k : ℤ) :
    ordinaryContinuousPullback R (𝟙 T) k = 𝟙 _ := by
  let C := constantPlus R T
  let I := nativePlusInjectiveComplex R T C
  let a := injectiveAugmentation R T C
  let u := Classical.choose (exists_constantDirectImageComplex R (𝟙 T))
  have hunit : constantDirectImageUnit R (𝟙 T) = 𝟙 (constantSheaf R T) := by
    have h := (Classical.choose_spec (exists_constantDirectImageUnit R (𝟙 T))).2
      (𝟙 (constantSheaf R T)) (by intro V r; rfl)
    exact h.symm
  have hu : u ≫ (CodexAIGC.DirectImageIdentity.complexIso R T C.obj).hom = 𝟙 _ := by
    apply HomologicalComplex.hom_ext
    intro n
    by_cases hn : n = 0
    · subst n
      simp only [HomologicalComplex.comp_f,CodexAIGC.DirectImageIdentity.complexIso_hom_f,
        HomologicalComplex.id_f,Category.comp_id]
      have h := (Classical.choose_spec (exists_constantDirectImageComplex R (𝟙 T))).1
      change u.f 0 = _ at h
      rw [h,hunit]
      change (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf R T)).hom ≫
        𝟙 _ ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf R T)).inv = 𝟙 _
      simp only [Category.id_comp,Iso.hom_inv_id]
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0
        (constantSheaf R T) n hn).eq_of_src _ _
  have hv : (constantToDerivedDirectImage R (𝟙 T)).hom =
      a ≫ (CodexAIGC.DirectImageIdentity.complexIso R T I).inv := by
    apply HomologicalComplex.hom_ext
    intro n
    have hun : u.f n = 𝟙 _ := by
      have h := HomologicalComplex.congr_hom hu n
      simp only [HomologicalComplex.comp_f,
        CodexAIGC.DirectImageIdentity.complexIso_hom_f,
        HomologicalComplex.id_f] at h
      exact (Category.comp_id (u.f n)).symm.trans h
    change u.f n ≫ (TopCat.Sheaf.pushforward (ModuleCat R) (𝟙 T)).map (a.f n) =
      a.f n ≫ 𝟙 _
    rw [hun,Category.id_comp,Category.comp_id]
    rfl
  have hv' : constantToDerivedDirectImage R (𝟙 T) =
      (ObjectProperty.homMk (a ≫ (CodexAIGC.DirectImageIdentity.complexIso R T I).inv) :
        C ⟶ derivedDirectImagePlus R (𝟙 T) C) := by
    apply ObjectProperty.hom_ext
    exact hv
  change (hypercohomologyComparisonFunctor T R k).map (constantToDerivedDirectImage R (𝟙 T)) ≫
    (derivedDirectImageHyperIso R (𝟙 T) C k).hom = 𝟙 _
  rw [hv']
  exact CodexAIGC.DirectImageIdentity.normalized_hyper_identity R T C k

private theorem ordinaryContinuousPullback_comp (R : Type) [CommRing R]
    {S T B : TopCat} (f : S ⟶ T) (g : T ⟶ B) (k : ℤ) :
    ordinaryContinuousPullback R (f ≫ g) k =
      ordinaryContinuousPullback R g k ≫ ordinaryContinuousPullback R f k := by
  let CS := constantPlus R S
  let CT := constantPlus R T
  let CB := constantPlus R B
  let IS := nativePlusInjectiveComplex R S CS
  let IT := nativePlusInjectiveComplex R T CT
  let IB := nativePlusInjectiveComplex R B CB
  let aS := injectiveAugmentation R S CS
  let aT := injectiveAugmentation R T CT
  let aB := injectiveAugmentation R B CB
  let vf := Classical.choose (exists_constantDirectImageComplex R f)
  let vg := Classical.choose (exists_constantDirectImageComplex R g)
  let vfg := Classical.choose (exists_constantDirectImageComplex R (f ≫ g))
  let uf := constantToDerivedDirectImage R f
  let ug := constantToDerivedDirectImage R g
  let ufg := constantToDerivedDirectImage R (f ≫ g)
  letI : HasDerivedCategory (ModuleSheaf R T) := HasDerivedCategory.standard (ModuleSheaf R T)
  letI : HasDerivedCategory (ModuleSheaf R B) := HasDerivedCategory.standard (ModuleSheaf R B)
  letI : QuasiIso aT := by dsimp [aT,injectiveAugmentation]; infer_instance
  letI : QuasiIso aB := by dsimp [aB,injectiveAugmentation]; infer_instance
  letI : (derivedDirectImagePlus R f (constantPlus R S)).obj.IsKInjective :=
    derivedDirectImage_isKInjective R f (constantPlus R S)
  letI : (derivedDirectImagePlus R g (constantPlus R T)).obj.IsKInjective :=
    derivedDirectImage_isKInjective R g (constantPlus R T)
  obtain ⟨lf,⟨hf⟩⟩ := CodexAIGC.KInjectiveLift.exists_lift aT uf.hom
  obtain ⟨lg,⟨hg⟩⟩ := CodexAIGC.KInjectiveLift.exists_lift aB ug.hom
  have hU := CodexAIGC.NormalizedConstantComposition.sheaf_comp R f g
    (constantDirectImageUnit R f) (constantDirectImageUnit R g) (constantDirectImageUnit R (f ≫ g))
    (Classical.choose_spec (exists_constantDirectImageUnit R f)).1
    (Classical.choose_spec (exists_constantDirectImageUnit R g)).1
    (Classical.choose_spec (exists_constantDirectImageUnit R (f ≫ g))).1
  have hV := CodexAIGC.NormalizedConstantComposition.complex_comp R f g
    (constantDirectImageUnit R f) (constantDirectImageUnit R g) (constantDirectImageUnit R (f ≫ g))
    hU vf vg vfg
    (Classical.choose_spec (exists_constantDirectImageComplex R f)).1
    (Classical.choose_spec (exists_constantDirectImageComplex R g)).1
    (Classical.choose_spec (exists_constantDirectImageComplex R (f ≫ g))).1
  let lfg : IB ⟶ derivedDirectImageComplex R (f ≫ g) CS :=
    lg ≫ directImageComplexMap R g lf ≫ (CodexAIGC.DirectImageComposition.complexIso R f g IS).hom
  have hfg : Homotopy ufg.hom (aB ≫ lfg) :=
    (CodexAIGC.DirectImageComposition.lift_comp_homotopy R f g aS aT aB
      vf vg vfg hV lf lg hf hg).symm
  let eS := nativeHypercohomologyComputedIso R S CS k
  let eT := nativeHypercohomologyComputedIso R T CT k
  let eB := nativeHypercohomologyComputedIso R B CB k
  let pf := ((nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)).map lf ≫
    (globalPushforwardComplexIso R f IS).hom
  let pg := ((nativeGlobalSections R B).mapHomologicalComplex (.up ℤ)).map lg ≫
    (globalPushforwardComplexIso R g IT).hom
  let pfg := ((nativeGlobalSections R B).mapHomologicalComplex (.up ℤ)).map lfg ≫
    (globalPushforwardComplexIso R (f ≫ g) IS).hom
  have Hf : ordinaryContinuousPullback R f k = eT.hom ≫ HomologicalComplex.homologyMap pf k ≫ eS.inv :=
    CodexAIGC.DirectImageRepresentative.formula R T f CT CS uf lf hf.symm k
  have Hg : ordinaryContinuousPullback R g k = eB.hom ≫ HomologicalComplex.homologyMap pg k ≫ eT.inv :=
    CodexAIGC.DirectImageRepresentative.formula R B g CB CT ug lg hg.symm k
  have Hfg : ordinaryContinuousPullback R (f ≫ g) k = eB.hom ≫ HomologicalComplex.homologyMap pfg k ≫ eS.inv :=
    CodexAIGC.DirectImageRepresentative.formula R B (f ≫ g) CB CS ufg lfg hfg k
  have hp : pfg = pg ≫ pf :=
    CodexAIGC.DirectImageComposition.sections_comp R f g IS IT IB lf lg
  rw [Hfg,Hg,Hf,hp,HomologicalComplex.homologyMap_comp]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]


private def openInclusion {T : TopCat} {V W : Opens T} (h : V ≤ W) :
    TopCat.of V ⟶ TopCat.of W :=
  TopCat.ofHom ⟨fun x => ⟨x.val,h x.property⟩,by fun_prop⟩

private def localDirectImageCohomologyPresheaf (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) (k : ℤ) :
    TopCat.Presheaf (ModuleCat R) T where
  obj V := ordinaryCohomology R (TopCat.of (Opens.comap f.hom V.unop)) k
  map {V W} u := ordinaryContinuousPullback R
    (openInclusion (T := S) (V := Opens.comap f.hom W.unop)
      (W := Opens.comap f.hom V.unop) (fun _ hx => (leOfHom u.unop) hx)) k
  map_id := by
    intro V
    let O := Opens.comap f.hom V.unop
    change ordinaryContinuousPullback R (openInclusion (T := S) (V := O) (W := O) le_rfl) k = 𝟙 _
    have h : openInclusion (T := S) (V := O) (W := O) le_rfl = 𝟙 (TopCat.of O) := by
      ext x
      rfl
    rw [h,ordinaryContinuousPullback_id]
  map_comp := by
    intro V W Z u v
    let A0 := Opens.comap f.hom Z.unop
    let A1 := Opens.comap f.hom W.unop
    let A2 := Opens.comap f.hom V.unop
    have h01 : A0 ≤ A1 := fun _ hx => (leOfHom v.unop) hx
    have h12 : A1 ≤ A2 := fun _ hx => (leOfHom u.unop) hx
    change ordinaryContinuousPullback R (openInclusion (T := S) (h01.trans h12)) k =
      ordinaryContinuousPullback R (openInclusion (T := S) h12) k ≫
        ordinaryContinuousPullback R (openInclusion (T := S) h01) k
    have h : openInclusion (T := S) (h01.trans h12) =
        openInclusion (T := S) h01 ≫ openInclusion (T := S) h12 := by
      ext x
      rfl
    rw [h,ordinaryContinuousPullback_comp]

private def localDirectImageCohomologySheaf (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) (k : ℤ) : ModuleSheaf R T :=
  (presheafToSheaf (Opens.grothendieckTopology T) (ModuleCat R)).obj
    (localDirectImageCohomologyPresheaf R f k)

private def localDirectImageCohomologyUnit (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) (k : ℤ) :
    localDirectImageCohomologyPresheaf R f k ⟶
      (localDirectImageCohomologySheaf R f k).obj :=
  (sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat R)).unit.app _


private def constantModuleSheaf (R : Type) [CommRing R] (T : TopCat) (M : ModuleCat R) :
    ModuleSheaf R T :=
  (CategoryTheory.constantSheaf (Opens.grothendieckTopology T) (ModuleCat R)).obj M

private def constantModuleSectionUnit (R : Type) [CommRing R] (T : TopCat) (M : ModuleCat R) :
    (Functor.const (Opens T)ᵒᵖ).obj M ⟶ (constantModuleSheaf R T M).obj :=
  (sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat R)).unit.app _


private def openToSpace {T : TopCat} (V : Opens T) : TopCat.of V ⟶ T :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩


private theorem exists_pullbackStalkIso (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (A : ModuleSheaf R T) (s : S) :
    ∃! e : moduleSheafStalk R ((TopCat.Sheaf.pullback (ModuleCat R) f).obj A) s ≅
      moduleSheafStalk R A (f s),
      ∀ (V : Opens T) (hs : f s ∈ V) (a : A.obj.obj (op V)),
        e.hom
          ((TopCat.Presheaf.germ
            ((TopCat.Sheaf.pullback (ModuleCat R) f).obj A).obj
            (Opens.comap f.hom V) s (by change f s ∈ V; exact hs)).hom
              ((((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).unit.app A).hom.app
                (op V)).hom a)) =
          (TopCat.Presheaf.germ A.obj V (f s) hs).hom a := by
  let e := CodexAIGC.SheafPullbackStalk.iso R f A s
  have he (V : Opens T) (hs : f s ∈ V) (a : A.obj.obj (op V)) :
      e.hom
        ((TopCat.Presheaf.germ ((TopCat.Sheaf.pullback (ModuleCat R) f).obj A).obj
          (Opens.comap f.hom V) s hs).hom
            ((((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).unit.app A).hom.app
              (op V)).hom a)) = (TopCat.Presheaf.germ A.obj V (f s) hs).hom a :=
    ConcreteCategory.congr_hom (CodexAIGC.SheafPullbackStalk.germ_normalized R f A s V hs) a
  refine ⟨e, he, ?_⟩
  intro g hg
  apply Iso.ext
  apply (cancel_epi e.inv).1
  apply TopCat.Presheaf.stalk_hom_ext A.obj
  intro V hs
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have hn := CodexAIGC.SheafPullbackStalk.germ_normalized R f A s V hs
  have hi : TopCat.Presheaf.germ A.obj V (f s) hs ≫ e.inv =
      (((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).unit.app A).hom.app (op V)) ≫
        TopCat.Presheaf.germ ((TopCat.Sheaf.pullback (ModuleCat R) f).obj A).obj
          (Opens.comap f.hom V) s hs := by
    apply (Iso.comp_inv_eq e).2
    exact (Category.assoc _ _ _).trans hn |>.symm
  have hia := ConcreteCategory.congr_hom hi a
  change g.hom (e.inv ((TopCat.Presheaf.germ A.obj V (f s) hs).hom a)) =
    e.hom (e.inv ((TopCat.Presheaf.germ A.obj V (f s) hs).hom a))
  exact (congrArg (fun z => g.hom z) hia).trans
    ((hg V hs a).trans ((he V hs a).symm.trans (congrArg (fun z => e.hom z) hia.symm)))

private def pullbackStalkIso (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (A : ModuleSheaf R T) (s : S) :=
  Classical.choose (exists_pullbackStalkIso R f A s)

private theorem exists_constantModuleStalkIso (R : Type) [CommRing R] (T : TopCat)
    (M : ModuleCat R) (s : T) :
    ∃! e : moduleSheafStalk R (constantModuleSheaf R T M) s ≅ M,
      ∀ (V : Opens T) (hs : s ∈ V) (a : M),
        e.hom ((TopCat.Presheaf.germ (constantModuleSheaf R T M).obj V s hs).hom
          (((constantModuleSectionUnit R T M).app (op V)).hom a))=a := by
  let P : TopCat.Presheaf (ModuleCat R) T := (Functor.const (Opens T)ᵒᵖ).obj M
  let D := (OpenNhds.inclusion s).op ⋙ P
  let c : Cocone D :=
    { pt := M
      ι := { app := fun _ => 𝟙 M, naturality := by intros; rfl } }
  let hc : IsColimit c :=
    { desc := fun q => q.ι.app (op (⊤ : OpenNhds s))
      fac := by
        intro q j
        have h := q.ι.naturality (homOfLE (show j.unop ≤ (⊤ : OpenNhds s) from le_top)).op
        change 𝟙 M ≫ q.ι.app j = q.ι.app (op (⊤ : OpenNhds s)) ≫ 𝟙 q.pt at h
        change 𝟙 M ≫ q.ι.app (op (⊤ : OpenNhds s)) = q.ι.app j
        exact (Category.id_comp (q.ι.app (op (⊤ : OpenNhds s)))).trans
          ((Category.comp_id (q.ι.app (op (⊤ : OpenNhds s)))).symm.trans
            (h.symm.trans (Category.id_comp (q.ι.app j))))
      uniq := by
        intro q v hv
        have h := hv (op (⊤ : OpenNhds s))
        change 𝟙 M ≫ v = q.ι.app (op (⊤ : OpenNhds s)) at h
        exact (Category.id_comp v).symm.trans h }
  let e0 : P.stalk s ≅ M := IsColimit.coconePointUniqueUpToIso (colimit.isColimit D) hc
  have he0 (V : Opens T) (hs : s ∈ V) : P.germ V s hs ≫ e0.hom = 𝟙 M :=
    IsColimit.comp_coconePointUniqueUpToIso_hom _ _ (op (⟨V, hs⟩ : OpenNhds s))
  let η := constantModuleSectionUnit R T M
  let F := TopCat.Presheaf.stalkFunctor (ModuleCat R) s
  letI : IsIso (F.map η) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso s (ModuleCat R) P
  let e : moduleSheafStalk R (constantModuleSheaf R T M) s ≅ M := (asIso (F.map η)).symm ≪≫ e0
  have he (V : Opens T) (hs : s ∈ V) :
      η.app (op V) ≫ (TopCat.Presheaf.germ (constantModuleSheaf R T M).obj V s hs) ≫ e.hom = 𝟙 M := by
    rw [← Category.assoc, ← TopCat.Presheaf.stalkFunctor_map_germ]
    have hcancel : F.map η ≫ e.hom = e0.hom := by
      change F.map η ≫ (inv (F.map η) ≫ e0.hom) = e0.hom
      exact IsIso.hom_inv_id_assoc _ _
    exact (Category.assoc (P.germ V s hs) (F.map η) e.hom).trans
      ((congrArg (fun u => P.germ V s hs ≫ u) hcancel).trans (he0 V hs))
  refine ⟨e, ?_, ?_⟩
  · intro V hs a
    exact ConcreteCategory.congr_hom (he V hs) a
  · intro g hg
    apply Iso.ext
    apply (cancel_epi (F.map η)).1
    apply TopCat.Presheaf.stalk_hom_ext P
    intro V hs
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have hmap := ConcreteCategory.congr_hom
      (TopCat.Presheaf.stalkFunctor_map_germ V s hs η) a
    change g.hom ((F.map η) ((P.germ V s hs) a)) = e.hom ((F.map η) ((P.germ V s hs) a))
    exact (congrArg (fun z => g.hom z) hmap).trans
      ((hg V hs a).trans ((ConcreteCategory.congr_hom (he V hs) a).symm.trans
        (congrArg (fun z => e.hom z) hmap.symm)))

private def constantModuleStalkIso (R : Type) [CommRing R] (T : TopCat)
    (M : ModuleCat R) (s : T) :=
  Classical.choose (exists_constantModuleStalkIso R T M s)


namespace NestedOpenRestriction

open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.NativeSheafCoefficients MixedHodge.PetersSteenbrink.Ch04
variable (R : Type) [CommRing R] {S : TopCat} {V O : Opens S} (h : V ≤ O)

private def map (A : ModuleSheaf R S) :
    (TopCat.Sheaf.pullback (ModuleCat R) O.inclusion').obj A ⟶
      (TopCat.Sheaf.pushforward (ModuleCat R) (openInclusion h)).obj
        ((TopCat.Sheaf.pullback (ModuleCat R) V.inclusion').obj A) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) O.inclusion').homEquiv A _).symm
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) V.inclusion').unit.app A)

private theorem unit_map (A : ModuleSheaf R S) :
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) O.inclusion').unit.app A ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) O.inclusion').map (map R h A) =
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) V.inclusion').unit.app A := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) O.inclusion'
  exact (adj.homEquiv_unit A _ (map R h A)).symm.trans ((adj.homEquiv A _).apply_symm_apply _)

private theorem naturality {A B : ModuleSheaf R S} (u : A ⟶ B) :
    (TopCat.Sheaf.pullback (ModuleCat R) O.inclusion').map u ≫ map R h B =
      map R h A ≫ (TopCat.Sheaf.pushforward (ModuleCat R) (openInclusion h)).map
        ((TopCat.Sheaf.pullback (ModuleCat R) V.inclusion').map u) := by
  let a := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) O.inclusion'
  apply (a.homEquiv _ _).injective
  rw [a.homEquiv_naturality_left,a.homEquiv_naturality_right]
  change u ≫ (a.homEquiv B _) (map R h B) = (a.homEquiv A _) (map R h A) ≫ _
  change u ≫ (a.homEquiv B _) ((a.homEquiv B _).symm _) =
    (a.homEquiv A _) ((a.homEquiv A _).symm _) ≫ _
  simp only [Equiv.apply_symm_apply]
  exact (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) V.inclusion').unit.naturality u


end NestedOpenRestriction

namespace NestedOpenSections

open MixedHodge
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.NativeSheafCoefficients MixedHodge.PetersSteenbrink.Ch04
variable (R : Type) [CommRing R] {S : TopCat} {V O : Opens S} (h : V ≤ O)

private theorem presheaf_map_to_top (B : TopCat.Presheaf (ModuleCat R) S)
    {U W : Opens S} (eU : U=⊤) (eW : W=⊤) (m : U ⟶ W) :
    B.map m.op ≫ eqToHom (congrArg (fun Z : Opens S => B.obj (op Z)) eU) =
      eqToHom (congrArg (fun Z : Opens S => B.obj (op Z)) eW) := by
  subst U
  subst W
  have hm : m = 𝟙 (⊤ : Opens S) := Subsingleton.elim _ _
  rw [hm]
  simp

private theorem unit_square (A : ModuleSheaf R S) :
    A.obj.map (homOfLE h).op ≫ OpenSectionsComparison.unit R V A =
      OpenSectionsComparison.unit R O A ≫ (NestedOpenRestriction.map R h A).hom.app (op ⊤) := by
  let B := (TopCat.Sheaf.pullback (ModuleCat R) V.inclusion').obj A
  let j := V.inclusion'
  let i := O.inclusion'
  let η := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) j).unit.app A
  let a := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) i).unit.app A
  let g := NestedOpenRestriction.map R h A
  let U := (Opens.map i).obj O
  let J := (Opens.map j).obj O
  let W := (Opens.map j).obj V
  have eU : U=⊤ := Opens.inclusion'_map_eq_top O
  have eW : W=⊤ := Opens.inclusion'_map_eq_top V
  have eJ : J=⊤ := by
    ext x
    change (x.val ∈ O) ↔ True
    exact iff_true_intro (h x.property)
  have nη := η.hom.naturality (homOfLE h).op
  change A.obj.map (homOfLE h).op ≫ η.hom.app (op V) =
    η.hom.app (op O) ≫ B.obj.map ((Opens.map j).map (homOfLE h)).op at nη
  have ht := presheaf_map_to_top R B.obj eW eJ ((Opens.map j).map (homOfLE h))
  have hleft : A.obj.map (homOfLE h).op ≫ OpenSectionsComparison.unit R V A =
      η.hom.app (op O) ≫ eqToHom (congrArg (fun Z : Opens (TopCat.of V) => B.obj.obj (op Z)) eJ) := by
    dsimp only [OpenSectionsComparison.unit]
    change A.obj.map (homOfLE h).op ≫ (η.hom.app (op V) ≫
      eqToHom (congrArg (fun Z : Opens (TopCat.of V) => B.obj.obj (op Z)) eW)) = _
    rw [← Category.assoc,nη,Category.assoc,ht]
  have hg := NatTrans.congr_app (congrArg (fun t => t.hom) (NestedOpenRestriction.unit_map R h A)) (op O)
  change a.hom.app (op O) ≫ g.hom.app (op U) = η.hom.app (op O) at hg
  have ng := eqToHom_naturality (fun Z : Opens (TopCat.of O) => g.hom.app (op Z)) eU
  have hright : OpenSectionsComparison.unit R O A ≫ g.hom.app (op ⊤) =
      η.hom.app (op O) ≫ eqToHom (congrArg (fun Z : Opens (TopCat.of V) => B.obj.obj (op Z)) eJ) := by
    dsimp only [OpenSectionsComparison.unit]
    rw [Category.assoc,← ng,← Category.assoc]
    change (a.hom.app (op O) ≫ g.hom.app (op U)) ≫ _ = _
    rw [hg]
  exact hleft.trans hright.symm

private theorem global_formula (A : ModuleSheaf R S) :
    (nativeGlobalSections R (TopCat.of O)).map (NestedOpenRestriction.map R h A) ≫
      (globalPushforwardIso R (openInclusion h)
        ((TopCat.Sheaf.pullback (ModuleCat R) V.inclusion').obj A)).hom ≫
      (OpenSectionsComparison.iso R V).hom.app A =
      (OpenSectionsComparison.iso R O).hom.app A ≫ A.obj.map (homOfLE h).op := by
  let B := (TopCat.Sheaf.pullback (ModuleCat R) V.inclusion').obj A
  let C := (TopCat.Sheaf.pullback (ModuleCat R) O.inclusion').obj A
  let g := NestedOpenRestriction.map R h A
  let eO := globalSectionsWholeIso (TopCat.of O) R
  let eV := globalSectionsWholeIso (TopCat.of V) R
  let uO := OpenSectionsComparison.unit R O A
  let uV := OpenSectionsComparison.unit R V A
  have hs := unit_square R h A
  have hg : g.hom.app (op ⊤) ≫ inv uV = inv uO ≫ A.obj.map (homOfLE h).op := by
    apply (cancel_epi uO).mp
    rw [← Category.assoc,← hs,Category.assoc,IsIso.hom_inv_id,Category.comp_id,IsIso.hom_inv_id_assoc]
  calc
   _ = ((nativeGlobalSections R (TopCat.of O)).map g ≫ eO.hom.app _) ≫ inv uV := by
     rw [OpenSectionsComparison.iso_hom_app]
     change (nativeGlobalSections R (TopCat.of O)).map g ≫
       (eO.hom.app _ ≫ eV.inv.app B) ≫ (eV.hom.app B ≫ inv uV) = _
     simp only [Category.assoc,Iso.inv_hom_id_app_assoc]
   _ = (eO.hom.app C ≫ g.hom.app (op ⊤)) ≫ inv uV := by
     exact congrArg (fun m => m ≫ inv uV) (eO.hom.naturality g)
   _ = _ := by
     rw [Category.assoc,hg,← Category.assoc,OpenSectionsComparison.iso_hom_app]


end NestedOpenSections

namespace NestedOpenCochain

open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.NativeSheafCoefficients MixedHodge.PetersSteenbrink.Ch04
variable (R : Type) [CommRing R] {S : TopCat} {V O : Opens S} (h : V ≤ O)

private def map (C : Complex R S) : inverseImageComplex R O.inclusion' C ⟶
    directImageComplex R (openInclusion h) (inverseImageComplex R V.inclusion' C) :=
  CochainComplex.ofHom (fun i => NestedOpenRestriction.map R h (C.X i)) (by
    intro i
    simpa only [inverseImageComplex,directImageComplex,CochainComplex.of_d] using
      (NestedOpenRestriction.naturality R h (C.d i (i+1))).symm)

private theorem naturality {C D : Complex R S} (u : C ⟶ D) :
    inverseImageComplexMap R O.inclusion' u ≫ map R h D =
      map R h C ≫ directImageComplexMap R (openInclusion h) (inverseImageComplexMap R V.inclusion' u) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact NestedOpenRestriction.naturality R h (u.f n)


end NestedOpenCochain

namespace DirectImageConstantReplacement

open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.NativeSheafCoefficients MixedHodge.PetersSteenbrink.Ch04
variable (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)

private theorem square (J : CochainComplex.Plus (ModuleSheaf R S))
    [∀ i : ℤ,Injective (J.obj.X i)] (u : constantPlus R S ⟶ J) [QuasiIso u.hom] :
    (constantToDerivedDirectImage R f).hom ≫
      (DirectImageAlternativeReplacement.targetArrow R f (constantPlus R S) J u).hom =
      Classical.choose (exists_constantDirectImageComplex R f) ≫ directImageComplexMap R f u.hom := by
  let c : nativePlusInjectiveComplex R S (constantPlus R S) ⟶ J.obj :=
    (NativeStrictReplacementNormalization.comparison R S (constantPlus R S) J u).hom
  have hc := congrArg (fun m => m.hom)
    (NativeStrictReplacementNormalization.augmentation_comp R S (constantPlus R S) J u)
  change injectiveAugmentation R S (constantPlus R S) ≫ c = u.hom at hc
  change (Classical.choose (exists_constantDirectImageComplex R f) ≫
    directImageComplexMap R f (injectiveAugmentation R S (constantPlus R S))) ≫
    directImageComplexMap R f c = _
  rw [Category.assoc,← DirectImageComposition.map_comp,hc]


end DirectImageConstantReplacement

private def evaluationSheafFunctor (R : Type) [CommRing R] (T : TopCat) (O : Opens T) :
    ModuleSheaf R T ⥤ ModuleCat R :=
  sheafToPresheaf (Opens.grothendieckTopology T) (ModuleCat R) ⋙
    (evaluation (Opens T)ᵒᵖ (ModuleCat R)).obj (op O)

private instance evaluationSheafFunctor_additive (R : Type) [CommRing R]
    (T : TopCat) (O : Opens T) : (evaluationSheafFunctor R T O).Additive where
  map_add := by intros; rfl

private theorem exists_evaluationCyclesIso (R : Type) [CommRing R] (T : TopCat)
    (O : Opens T) (C : Complex R T) (k : ℤ) :
    ∃! e : (((evaluationSheafFunctor R T O).mapHomologicalComplex (.up ℤ)).obj C).cycles k ≅
      (evaluationSheafFunctor R T O).obj (C.cycles k),
      e.hom ≫ (evaluationSheafFunctor R T O).map (C.iCycles k) =
        (((evaluationSheafFunctor R T O).mapHomologicalComplex (.up ℤ)).obj C).iCycles k :=
  by
    let F := evaluationSheafFunctor R T O
    letI : PreservesLimits F := by dsimp [F, evaluationSheafFunctor]; infer_instance
    let K := (F.mapHomologicalComplex (.up ℤ)).obj C
    let h := isLimitForkMapOfIsLimit' F (C.iCycles_d k (k+1))
      (C.cyclesIsKernel k (k+1) (by simp))
    let e : K.cycles k ≅ F.obj (C.cycles k) :=
      IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel k (k+1) (by simp)) h
    have he : e.hom ≫ F.map (C.iCycles k) = K.iCycles k :=
      IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
    refine ⟨e, he, ?_⟩
    intro u hu
    apply Iso.ext
    apply (cancel_mono (F.map (C.iCycles k))).1
    exact hu.trans he.symm

private def evaluationCyclesIso (R : Type) [CommRing R] (T : TopCat)
    (O : Opens T) (C : Complex R T) (k : ℤ) :=
  Classical.choose (exists_evaluationCyclesIso R T O C k)

private theorem exists_evaluationHomologyComparison (R : Type) [CommRing R] (T : TopCat)
    (O : Opens T) (C : Complex R T) (k : ℤ) :
    ∃! u : (((evaluationSheafFunctor R T O).mapHomologicalComplex (.up ℤ)).obj C).homology k ⟶
      (evaluationSheafFunctor R T O).obj (C.homology k),
      ((((evaluationSheafFunctor R T O).mapHomologicalComplex (.up ℤ)).obj C).homologyπ k) ≫ u =
        (evaluationCyclesIso R T O C k).hom ≫
          (evaluationSheafFunctor R T O).map (C.homologyπ k) := by
  let F := evaluationSheafFunctor R T O
  letI : PreservesLimits F := by dsimp [F, evaluationSheafFunctor]; infer_instance
  let K := (F.mapHomologicalComplex (.up ℤ)).obj C
  let e := evaluationCyclesIso R T O C k
  have he : e.hom ≫ F.map (C.iCycles k) = K.iCycles k :=
    (Classical.choose_spec (exists_evaluationCyclesIso R T O C k)).1
  have hc : K.toCycles (k-1) k ≫ e.hom = F.map (C.toCycles (k-1) k) := by
    apply (cancel_mono (F.map (C.iCycles k))).1
    rw [Category.assoc, he, K.toCycles_i, ← F.map_comp, C.toCycles_i]
    rfl
  have hz : K.toCycles (k-1) k ≫ (e.hom ≫ F.map (C.homologyπ k)) = 0 := by
    rw [← Category.assoc, hc, ← F.map_comp, C.toCycles_comp_homologyπ, F.map_zero]
  let d := CokernelCofork.IsColimit.desc' (K.homologyIsCokernel (k-1) k (by simp))
    (e.hom ≫ F.map (C.homologyπ k)) hz
  refine ⟨d.val, d.property, ?_⟩
  intro u hu
  exact (cancel_epi (K.homologyπ k)).1 (hu.trans d.property.symm)

private def evaluationHomologyComparison (R : Type) [CommRing R] (T : TopCat)
    (O : Opens T) (C : Complex R T) (k : ℤ) :=
  Classical.choose (exists_evaluationHomologyComparison R T O C k)

private def constantPullbackComparison (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T) :
    (TopCat.Sheaf.pullback (ModuleCat R) f).obj (constantSheaf R T) ⟶ constantSheaf R S :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).homEquiv
    (constantSheaf R T) (constantSheaf R S)).symm (constantDirectImageUnit R f)

private theorem constantPullbackComparison_isIso (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) : IsIso (constantPullbackComparison R f) := by
  let A := constantSheaf R T
  let B := (TopCat.Sheaf.pullback (ModuleCat R) f).obj A
  let C := constantSheaf R S
  let g : B ⟶ C := constantPullbackComparison R f
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso g).2
  intro s
  let M := ModuleCat.of R R
  let U := Opens.comap f.hom (⊤ : Opens T)
  have hs : s ∈ U := by simp [U]
  let F := TopCat.Presheaf.stalkFunctor (ModuleCat R) s
  let eP := pullbackStalkIso R f A s
  let eT := constantModuleStalkIso R T M (f s)
  let eS := constantModuleStalkIso R S M s
  let ep := eP ≪≫ eT
  let aT := (constantSectionUnit R T).app (op ⊤)
  let H := ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).unit.app A).hom.app (op ⊤)
  let G := TopCat.Presheaf.germ B.obj U s hs
  let gen : M ⟶ F.obj B.obj := aT ≫ H ≫ G
  have hP : H ≫ G ≫ eP.hom = TopCat.Presheaf.germ A.obj ⊤ (f s) (by simp) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact (Classical.choose_spec (exists_pullbackStalkIso R f A s)).1 ⊤ (by simp) a
  have hT : aT ≫ TopCat.Presheaf.germ A.obj ⊤ (f s) (by simp) ≫ eT.hom = 𝟙 M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact (Classical.choose_spec (exists_constantModuleStalkIso R T M (f s))).1 ⊤ (by simp) a
  have hgen : gen ≫ ep.hom = 𝟙 M := by
    have h := (congrArg (fun t => aT ≫ t ≫ eT.hom) hP).trans hT
    simpa only [gen, ep, Iso.trans_hom, Category.assoc] using h
  have hegen : gen = ep.inv :=
    (cancel_mono ep.hom).1 (hgen.trans ep.inv_hom_id.symm)
  letI : IsIso gen := by rw [hegen]; infer_instance
  let v := F.map g.hom
  have hG : G ≫ v = g.hom.app (op U) ≫ TopCat.Presheaf.germ C.obj U s hs :=
    TopCat.Presheaf.stalkFunctor_map_germ U s hs g.hom
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f
  have hu : adj.unit.app A ≫ (TopCat.Sheaf.pushforward (ModuleCat R) f).map g =
      constantDirectImageUnit R f :=
    (adj.homEquiv_unit A C g).symm.trans
      ((adj.homEquiv A C).apply_symm_apply (constantDirectImageUnit R f))
  have hU : H ≫ g.hom.app (op U) = (constantDirectImageUnit R f).hom.app (op ⊤) :=
    NatTrans.congr_app (congrArg (fun t => t.hom) hu) (op ⊤)
  have hc : aT ≫ (constantDirectImageUnit R f).hom.app (op ⊤) =
      (constantSectionUnit R S).app (op U) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact (Classical.choose_spec (exists_constantDirectImageUnit R f)).1 ⊤ a
  have hS : (constantSectionUnit R S).app (op U) ≫
      TopCat.Presheaf.germ C.obj U s hs ≫ eS.hom = 𝟙 M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact (Classical.choose_spec (exists_constantModuleStalkIso R S M s)).1 U hs a
  have hv : gen ≫ v ≫ eS.hom = 𝟙 M := by
    calc
      gen ≫ v ≫ eS.hom = aT ≫ H ≫ g.hom.app (op U) ≫
          TopCat.Presheaf.germ C.obj U s hs ≫ eS.hom := by
        simpa only [gen, Category.assoc] using
          congrArg (fun t => aT ≫ H ≫ t ≫ eS.hom) hG
      _ = aT ≫ (constantDirectImageUnit R f).hom.app (op ⊤) ≫
          TopCat.Presheaf.germ C.obj U s hs ≫ eS.hom := by
        simpa only [Category.assoc] using congrArg
          (fun t => aT ≫ t ≫ TopCat.Presheaf.germ C.obj U s hs ≫ eS.hom) hU
      _ = (constantSectionUnit R S).app (op U) ≫
          TopCat.Presheaf.germ C.obj U s hs ≫ eS.hom := by
        simpa only [Category.assoc] using congrArg
          (fun t => t ≫ TopCat.Presheaf.germ C.obj U s hs ≫ eS.hom) hc
      _ = 𝟙 M := hS
  have hgv : gen ≫ v = eS.inv := (cancel_mono eS.hom).1
    ((Category.assoc _ _ _).trans (hv.trans eS.inv_hom_id.symm))
  letI : IsIso (gen ≫ v) := by rw [hgv]; infer_instance
  exact IsIso.of_isIso_comp_left gen v

private def constantPullbackIso (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T) := by
  letI := constantPullbackComparison_isIso R f
  exact asIso (constantPullbackComparison R f)

private theorem exists_constantPullbackUnitComplex (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) :
    ∃! u : constantComplex R S ⟶ inverseImageComplex R f (constantComplex R T),
      u.f 0 =
        (singleObjXSelf (.up ℤ) 0 (constantSheaf R S)).hom ≫
          (constantPullbackIso R f).inv ≫
          (TopCat.Sheaf.pullback (ModuleCat R) f).map
            (singleObjXSelf (.up ℤ) 0 (constantSheaf R T)).inv := by
  let F : ModuleSheaf R T ⥤ ModuleSheaf R S := TopCat.Sheaf.pullback (ModuleCat R) f
  letI : F.IsLeftAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isLeftAdjoint
  let C : CochainComplex (ModuleSheaf R S) ℤ := inverseImageComplex R f (constantComplex R T)
  letI : CochainComplex.IsStrictlyLE C 0 := by
    refine (CochainComplex.isStrictlyLE_iff C 0).2 ?_
    intro i hi
    exact F.map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0
      (constantSheaf R T) i (by omega))
  exact CodexAIGC.SingleDegreeChainMap.exists_map (constantSheaf R S) C
    ((singleObjXSelf (.up ℤ) 0 (constantSheaf R S)).hom ≫
      (constantPullbackIso R f).inv ≫
        F.map (singleObjXSelf (.up ℤ) 0 (constantSheaf R T)).inv)

private def constantPullbackUnitComplex (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T) :=
  Classical.choose (exists_constantPullbackUnitComplex R f)

private theorem comapOpenSelfEquality {S : TopCat} (O : Opens S) :
    Opens.comap (openToSpace O).hom O=⊤ := by
  ext x
  simp [openToSpace,x.property]

private def openSectionsUnit (R : Type) [CommRing R] {S : TopCat} (O : Opens S)
    (A : ModuleSheaf R S) :
    A.obj.obj (op O) ⟶
      ((TopCat.Sheaf.pullback (ModuleCat R) (openToSpace O)).obj A).obj.obj (op ⊤) :=
  (((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) (openToSpace O)).unit.app A).hom.app
    (op O)) ≫
    eqToHom (congrArg (fun V : Opens (TopCat.of O) =>
      ((TopCat.Sheaf.pullback (ModuleCat R) (openToSpace O)).obj A).obj.obj (op V))
        (comapOpenSelfEquality O))

private theorem openSectionsUnit_isIso (R : Type) [CommRing R] {S : TopCat} (O : Opens S)
    (A : ModuleSheaf R S) : IsIso (openSectionsUnit R O A) := by
  change IsIso (OpenSectionsComparison.unit R O A)
  infer_instance

private instance nativeGlobalSectionsZeroCh04 (R : Type) [CommRing R] (T : TopCat) :
    (nativeGlobalSections R T).PreservesZeroMorphisms where
  map_zero := by
    intro A B
    exact Functor.map_zero (nativeGlobalSections R T) A B

private instance nativeGlobalSectionsAdditiveCh04 (R : Type) [CommRing R] (T : TopCat) :
    (nativeGlobalSections R T).Additive :=
  Functor.additive_of_preserves_binary_products _

private def openGlobalComplexIso (R : Type) [CommRing R] {S : TopCat} (O : Opens S)
    (C : Complex R S) :
    letI := nativeGlobalSectionsZeroCh04 R (TopCat.of O)
    (((nativeGlobalSections R (TopCat.of O)).mapHomologicalComplex (.up ℤ)).obj
      (inverseImageComplex R (openToSpace O) C)) ≅
    (((evaluationSheafFunctor R S O).mapHomologicalComplex (.up ℤ)).obj C) :=
  by
  letI := nativeGlobalSectionsZeroCh04 R (TopCat.of O)
  exact Hom.isoOfComponents (fun k => (OpenSectionsComparison.iso R O).app (C.X k)) (by
    intro i j hij
    have hij' : i+1 = j := hij
    subst j
    simp only [Functor.mapHomologicalComplex_obj_d, inverseImageComplex, CochainComplex.of_d]
    exact ((OpenSectionsComparison.iso R O).hom.naturality (C.d i (i+1))).symm)

private def openInjectiveConstantPlus (R : Type) [CommRing R] (S : TopCat) (O : Opens S) :
    CochainComplex.Plus (ModuleSheaf R (TopCat.of O)) :=
  ⟨inverseImageComplex R (openToSpace O)
    (nativePlusInjectiveComplex R S (constantPlus R S)),by
    let F : ModuleSheaf R S ⥤ ModuleSheaf R (TopCat.of O) :=
      TopCat.Sheaf.pullback (ModuleCat R) (openToSpace O)
    letI : F.IsLeftAdjoint :=
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) (openToSpace O)).isLeftAdjoint
    refine ⟨nativePlusLowerBound R S (constantPlus R S) - 1,
      (CochainComplex.isStrictlyGE_iff _ _).2 ?_⟩
    intro i hi
    exact F.map_isZero ((nativePlusInjectiveComplex R S (constantPlus R S)).isZero_of_isStrictlyGE
      (nativePlusLowerBound R S (constantPlus R S) - 1) i hi)⟩

private def openInjectiveConstantAugmentation (R : Type) [CommRing R] (S : TopCat) (O : Opens S) :
    constantComplex R (TopCat.of O) ⟶ (openInjectiveConstantPlus R S O).obj :=
  constantPullbackUnitComplex R (openToSpace O) ≫
    inverseImageComplexMap R (openToSpace O) (injectiveAugmentation R S (constantPlus R S))

private theorem openInjectiveConstant_isKInjective (R : Type) [CommRing R] (S : TopCat) (O : Opens S) :
    (openInjectiveConstantPlus R S O).obj.IsKInjective := by
  let C := (openInjectiveConstantPlus R S O).obj
  obtain ⟨n,hn⟩ := (openInjectiveConstantPlus R S O).property
  letI : C.IsStrictlyGE n := hn
  letI (i : ℤ) : Injective (C.X i) := by
    letI : Injective ((nativePlusInjectiveComplex R S (constantPlus R S)).X i) :=
      nativeComplexInjectiveReplacement_degree_injective R S (constantPlus R S).obj
        (nativePlusLowerBound R S (constantPlus R S)) i
    change Injective ((TopCat.Sheaf.pullback (ModuleCat R) O.inclusion').obj
      ((nativePlusInjectiveComplex R S (constantPlus R S)).X i))
    exact CodexAIGC.OpenRestrictionInjective.pullback_injective R O _
  exact CochainComplex.isKInjective_of_injective C n

private theorem openInjectiveConstantAugmentation_quasiIso (R : Type) [CommRing R]
    (S : TopCat) (O : Opens S) :
    QuasiIso (openInjectiveConstantAugmentation R S O) := by
  let f := openToSpace O
  let F := TopCat.Sheaf.pullback (ModuleCat R) f
  let u := constantPullbackUnitComplex R f
  letI : IsIso u := by
    haveI (i : ℤ) : IsIso (u.f i) := by
      by_cases hi : i=0
      · subst i
        have h := (Classical.choose_spec (exists_constantPullbackUnitComplex R f)).1
        change u.f 0 = _ at h
        rw [h]
        infer_instance
      · have hS := HomologicalComplex.isZero_single_obj_X (.up ℤ) 0
          (constantSheaf R (TopCat.of O)) i hi
        have hT := F.map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0
          (constantSheaf R S) i hi)
        exact isIso_of_source_target_iso_zero (u.f i) hS.isoZero hT.isoZero
    exact HomologicalComplex.Hom.isIso_of_components u
  let a := injectiveAugmentation R S (constantPlus R S)
  letI : QuasiIso a := by dsimp [a,injectiveAugmentation]; infer_instance
  letI : QuasiIso (inverseImageComplexMap R f a) :=
    CodexAIGC.InverseImageHomology.map_quasiIso R f a
  change QuasiIso (u ≫ inverseImageComplexMap R f a)
  infer_instance

private def ordinaryOpenInjectiveCohomologyIso (R : Type) [CommRing R]
    (S : TopCat) (O : Opens S) (k : ℤ) :
    ordinaryCohomology R (TopCat.of O) k ≅
      ((((evaluationSheafFunctor R S O).mapHomologicalComplex (.up ℤ)).obj
        (nativePlusInjectiveComplex R S (constantPlus R S))).homology k) := by
  letI := openInjectiveConstant_isKInjective R S O
  letI := openInjectiveConstantAugmentation_quasiIso R S O
  exact nativeHypercohomologyAnyReplacementIso R (TopCat.of O) (constantPlus R (TopCat.of O))
    (openInjectiveConstantPlus R S O).obj (openInjectiveConstantAugmentation R S O) k ≪≫
    (homologyFunctor (ModuleCat R) (.up ℤ) k).mapIso
      (openGlobalComplexIso R O (nativePlusInjectiveComplex R S (constantPlus R S)))

private def evaluateDirectImageComplexIso (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (O : Opens T) :
    (((evaluationSheafFunctor R T O).mapHomologicalComplex (.up ℤ)).obj
      (derivedDirectImagePlus R f (constantPlus R S)).obj) ≅
    (((evaluationSheafFunctor R S (Opens.comap f.hom O)).mapHomologicalComplex (.up ℤ)).obj
      (nativePlusInjectiveComplex R S (constantPlus R S))) :=
  Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    have hij' : i+1 = j := hij
    subst j
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    simp only [Functor.mapHomologicalComplex_obj_d, derivedDirectImagePlus,
      derivedDirectImageComplex, directImageComplex, CochainComplex.of_d]
    rfl)

private def localDirectImageInjectiveIso (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (O : Opens T) (k : ℤ) :
    ordinaryCohomology R (TopCat.of (Opens.comap f.hom O)) k ≅
      ((((evaluationSheafFunctor R T O).mapHomologicalComplex (.up ℤ)).obj
        (derivedDirectImagePlus R f (constantPlus R S)).obj).homology k) :=
  ordinaryOpenInjectiveCohomologyIso R S (Opens.comap f.hom O) k ≪≫
    ((homologyFunctor (ModuleCat R) (.up ℤ) k).mapIso
      (evaluateDirectImageComplexIso R f O)).symm

section CodexAIGCNestedConstantProbe
variable (R : Type) [CommRing R] {S : TopCat} {V O : Opens S} (h : V ≤ O)

private theorem codex_constant_unit_pull (U : Opens S) :
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) U.inclusion').unit.app (constantSheaf R S) ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) U.inclusion').map (constantPullbackComparison R U.inclusion') =
      constantDirectImageUnit R U.inclusion' := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) U.inclusion'
  exact (adj.homEquiv_unit _ _ _).symm.trans ((adj.homEquiv _ _).apply_symm_apply _)

private theorem codex_nested_constant (h : V ≤ O) :
    NestedOpenRestriction.map R h (constantSheaf R S) ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (openInclusion h)).map (constantPullbackComparison R V.inclusion') =
      constantPullbackComparison R O.inclusion' ≫ constantDirectImageUnit R (openInclusion h) := by
  let a := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) O.inclusion'
  let P := TopCat.Sheaf.pushforward (ModuleCat R) O.inclusion'
  let Q := TopCat.Sheaf.pushforward (ModuleCat R) V.inclusion'
  let F := TopCat.Sheaf.pushforward (ModuleCat R) (openInclusion h)
  let A := constantSheaf R S
  let g := NestedOpenRestriction.map R h A
  let cO := constantPullbackComparison R O.inclusion'
  let cV := constantPullbackComparison R V.inclusion'
  have hc := NormalizedConstantComposition.sheaf_comp R (openInclusion h) O.inclusion'
    (constantDirectImageUnit R (openInclusion h)) (constantDirectImageUnit R O.inclusion')
    (constantDirectImageUnit R V.inclusion')
    (Classical.choose_spec (exists_constantDirectImageUnit R (openInclusion h))).1
    (Classical.choose_spec (exists_constantDirectImageUnit R O.inclusion')).1
    (Classical.choose_spec (exists_constantDirectImageUnit R V.inclusion')).1
  apply (a.homEquiv _ _).injective
  rw [a.homEquiv_unit,a.homEquiv_unit]
  change a.unit.app A ≫ P.map (g ≫ F.map cV) = a.unit.app A ≫ P.map (cO ≫ _)
  rw [P.map_comp,P.map_comp,← Category.assoc, NestedOpenRestriction.unit_map]
  change (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) V.inclusion').unit.app A ≫ Q.map cV =
    a.unit.app A ≫ P.map cO ≫ P.map (constantDirectImageUnit R (openInclusion h))
  rw [codex_constant_unit_pull,← Category.assoc,codex_constant_unit_pull]
  exact hc

private theorem codex_nested_constant_inv :
    (constantPullbackIso R O.inclusion').inv ≫ NestedOpenRestriction.map R h (constantSheaf R S) =
      constantDirectImageUnit R (openInclusion h) ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) (openInclusion h)).map (constantPullbackIso R V.inclusion').inv := by
  let eO := constantPullbackIso R O.inclusion'
  let eV := constantPullbackIso R V.inclusion'
  let F := TopCat.Sheaf.pushforward (ModuleCat R) (openInclusion h)
  have hs := codex_nested_constant R h
  change NestedOpenRestriction.map R h (constantSheaf R S) ≫ F.map eV.hom =
    eO.hom ≫ constantDirectImageUnit R (openInclusion h) at hs
  apply (cancel_epi eO.hom).mp
  change eO.hom ≫ (eO.inv ≫ NestedOpenRestriction.map R h (constantSheaf R S)) =
    eO.hom ≫ (constantDirectImageUnit R (openInclusion h) ≫ F.map eV.inv)
  simp only [Iso.hom_inv_id_assoc]
  rw [← Category.assoc,← hs,Category.assoc,← F.map_comp,eV.hom_inv_id,F.map_id,Category.comp_id]

private theorem codex_nested_constant_complex :
    constantPullbackUnitComplex R O.inclusion' ≫ NestedOpenCochain.map R h (constantComplex R S) =
      Classical.choose (exists_constantDirectImageComplex R (openInclusion h)) ≫
        directImageComplexMap R (openInclusion h) (constantPullbackUnitComplex R V.inclusion') := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : n=0
  · subst n
    let FO := TopCat.Sheaf.pullback (ModuleCat R) O.inclusion'
    let FV := TopCat.Sheaf.pullback (ModuleCat R) V.inclusion'
    let F := TopCat.Sheaf.pushforward (ModuleCat R) (openInclusion h)
    let a := singleObjXSelf (.up ℤ) 0 (constantSheaf R S)
    let b := singleObjXSelf (.up ℤ) 0 (constantSheaf R (TopCat.of O))
    let c := singleObjXSelf (.up ℤ) 0 (constantSheaf R (TopCat.of V))
    have hO := (Classical.choose_spec (exists_constantPullbackUnitComplex R O.inclusion')).1
    have hV := (Classical.choose_spec (exists_constantPullbackUnitComplex R V.inclusion')).1
    have hF := (Classical.choose_spec (exists_constantDirectImageComplex R (openInclusion h))).1
    change (constantPullbackUnitComplex R O.inclusion').f 0 = _ at hO
    change (constantPullbackUnitComplex R V.inclusion').f 0 = _ at hV
    simp only [HomologicalComplex.comp_f]
    rw [hO,hF]
    change (b.hom ≫ (constantPullbackIso R O.inclusion').inv ≫ FO.map a.inv) ≫
      NestedOpenRestriction.map R h ((constantComplex R S).X 0) =
      (b.hom ≫ constantDirectImageUnit R (openInclusion h) ≫ F.map c.inv) ≫
        F.map ((constantPullbackUnitComplex R V.inclusion').f 0)
    rw [hV]
    change (b.hom ≫ (constantPullbackIso R O.inclusion').inv ≫ FO.map a.inv) ≫
      NestedOpenRestriction.map R h ((constantComplex R S).X 0) =
      (b.hom ≫ constantDirectImageUnit R (openInclusion h) ≫ F.map c.inv) ≫
        F.map (c.hom ≫ (constantPullbackIso R V.inclusion').inv ≫ FV.map a.inv)
    have hn := NestedOpenRestriction.naturality R h a.inv
    change FO.map a.inv ≫ NestedOpenRestriction.map R h ((constantComplex R S).X 0) =
      NestedOpenRestriction.map R h (constantSheaf R S) ≫ F.map (FV.map a.inv) at hn
    have hc : F.map c.inv ≫ F.map c.hom = 𝟙 _ := by
      rw [← F.map_comp,c.inv_hom_id,F.map_id]
    simp only [Functor.map_comp,Category.assoc]
    rw [reassoc_of% hc]
    change b.hom ≫ (constantPullbackIso R O.inclusion').inv ≫
      (FO.map a.inv ≫ NestedOpenRestriction.map R h ((constantComplex R S).X 0)) = _
    rw [hn]
    rw [reassoc_of% (codex_nested_constant_inv R h)]
  · exact (isZero_single_obj_X (.up ℤ) 0 (constantSheaf R (TopCat.of O)) n hn).eq_of_src _ _

private theorem codex_nested_augmentation :
    Classical.choose (exists_constantDirectImageComplex R (openInclusion h)) ≫
      directImageComplexMap R (openInclusion h) (openInjectiveConstantAugmentation R S V) =
      openInjectiveConstantAugmentation R S O ≫ NestedOpenCochain.map R h
        (nativePlusInjectiveComplex R S (constantPlus R S)) := by
  let a := injectiveAugmentation R S (constantPlus R S)
  change Classical.choose (exists_constantDirectImageComplex R (openInclusion h)) ≫
    directImageComplexMap R (openInclusion h)
      (constantPullbackUnitComplex R V.inclusion' ≫ inverseImageComplexMap R V.inclusion' a) =
    (constantPullbackUnitComplex R O.inclusion' ≫ inverseImageComplexMap R O.inclusion' a) ≫
      NestedOpenCochain.map R h (nativePlusInjectiveComplex R S (constantPlus R S))
  rw [DirectImageComposition.map_comp,← Category.assoc,← codex_nested_constant_complex,
    Category.assoc,← NestedOpenCochain.naturality,← Category.assoc]

end CodexAIGCNestedConstantProbe

section CodexAIGCEvaluationRestrictionProbe
variable (R : Type) [CommRing R] {S : TopCat} {V O : Opens S} (h : V ≤ O)

private def codex_eval_restriction (C : Complex R S) :
    ((evaluationSheafFunctor R S O).mapHomologicalComplex (.up ℤ)).obj C ⟶
      ((evaluationSheafFunctor R S V).mapHomologicalComplex (.up ℤ)).obj C where
  f i := (C.X i).obj.map (homOfLE h).op
  comm' i j _hij := (C.d i j).hom.naturality (homOfLE h).op

private theorem codex_eval_cycles_restriction (C : Complex R S) (k : ℤ) :
    cyclesMap (codex_eval_restriction R h C) k ≫ (evaluationCyclesIso R S V C k).hom =
      (evaluationCyclesIso R S O C k).hom ≫ (C.cycles k).obj.map (homOfLE h).op := by
  letI : PreservesLimits (evaluationSheafFunctor R S V) := by
    dsimp [evaluationSheafFunctor]; infer_instance
  have hV := (Classical.choose_spec (exists_evaluationCyclesIso R S V C k)).1
  have hO := (Classical.choose_spec (exists_evaluationCyclesIso R S O C k)).1
  change (evaluationCyclesIso R S V C k).hom ≫ _ = _ at hV
  change (evaluationCyclesIso R S O C k).hom ≫ _ = _ at hO
  apply (cancel_mono ((evaluationSheafFunctor R S V).map (C.iCycles k))).mp
  rw [Category.assoc,hV,cyclesMap_i,Category.assoc]
  have hn := (C.iCycles k).hom.naturality (homOfLE h).op
  change (C.cycles k).obj.map (homOfLE h).op ≫
    (evaluationSheafFunctor R S V).map (C.iCycles k) =
    (evaluationSheafFunctor R S O).map (C.iCycles k) ≫ (codex_eval_restriction R h C).f k at hn
  rw [hn,← Category.assoc,hO]

private theorem codex_eval_homology_restriction (C : Complex R S) (k : ℤ) :
    homologyMap (codex_eval_restriction R h C) k ≫ evaluationHomologyComparison R S V C k =
      evaluationHomologyComparison R S O C k ≫ (C.homology k).obj.map (homOfLE h).op := by
  have hV := (Classical.choose_spec (exists_evaluationHomologyComparison R S V C k)).1
  have hO := (Classical.choose_spec (exists_evaluationHomologyComparison R S O C k)).1
  change _ ≫ evaluationHomologyComparison R S V C k = _ at hV
  change _ ≫ evaluationHomologyComparison R S O C k = _ at hO
  apply (cancel_epi ((((evaluationSheafFunctor R S O).mapHomologicalComplex (.up ℤ)).obj C).homologyπ k)).mp
  rw [homologyπ_naturality_assoc,hV,← Category.assoc,codex_eval_cycles_restriction]
  rw [Category.assoc]
  have hp := (C.homologyπ k).hom.naturality (homOfLE h).op
  change (C.cycles k).obj.map (homOfLE h).op ≫ (evaluationSheafFunctor R S V).map (C.homologyπ k) =
    (evaluationSheafFunctor R S O).map (C.homologyπ k) ≫ (C.homology k).obj.map (homOfLE h).op at hp
  rw [hp,← Category.assoc,← hO]
  rfl

private theorem codex_open_global_restriction (C : Complex R S) :
    letI := nativeGlobalSectionsZeroCh04 R (TopCat.of O)
    letI := nativeGlobalSectionsZeroCh04 R (TopCat.of V)
    ((nativeGlobalSections R (TopCat.of O)).mapHomologicalComplex (.up ℤ)).map
        (NestedOpenCochain.map R h C) ≫
      (globalPushforwardComplexIso R (openInclusion h) (inverseImageComplex R V.inclusion' C)).hom ≫
      (openGlobalComplexIso R V C).hom =
      (openGlobalComplexIso R O C).hom ≫ codex_eval_restriction R h C := by
  apply HomologicalComplex.hom_ext
  intro n
  exact NestedOpenSections.global_formula R h (C.X n)

end CodexAIGCEvaluationRestrictionProbe

section CodexAIGCOpenInjectiveDefinitionProbe
variable (R : Type) [CommRing R] {S : TopCat}

private theorem codex_ordinary_open_hom (U : Opens S) (k : ℤ) :
    letI := openInjectiveConstant_isKInjective R S U
    letI := openInjectiveConstantAugmentation_quasiIso R S U
    (ordinaryOpenInjectiveCohomologyIso R S U k).hom =
      (nativeHypercohomologyAnyReplacementIso R (TopCat.of U) (constantPlus R (TopCat.of U))
        (openInjectiveConstantPlus R S U).obj (openInjectiveConstantAugmentation R S U) k).hom ≫
        homologyMap (openGlobalComplexIso R U (nativePlusInjectiveComplex R S (constantPlus R S))).hom k := rfl

end CodexAIGCOpenInjectiveDefinitionProbe

section CodexAIGCOpenInjectiveNaturalityProbe
variable (R : Type) [CommRing R] {S : TopCat} {V O : Opens S} (h : V ≤ O)

private theorem codex_openInjective_degree (U : Opens S) (i : ℤ) :
    Injective ((openInjectiveConstantPlus R S U).obj.X i) := by
  letI : Injective ((nativePlusInjectiveComplex R S (constantPlus R S)).X i) :=
    nativeComplexInjectiveReplacement_degree_injective R S (constantPlus R S).obj
      (nativePlusLowerBound R S (constantPlus R S)) i
  exact CodexAIGC.OpenRestrictionInjective.pullback_injective R U _

private theorem codex_ordinary_open_formula (k : ℤ) :
    letI := openInjectiveConstant_isKInjective R S O
    letI := openInjectiveConstant_isKInjective R S V
    letI := openInjectiveConstantAugmentation_quasiIso R S O
    letI := openInjectiveConstantAugmentation_quasiIso R S V
    letI := nativeGlobalSectionsZeroCh04 R (TopCat.of O)
    ordinaryContinuousPullback R (openInclusion h) k ≫
      (nativeHypercohomologyAnyReplacementIso R (TopCat.of V) (constantPlus R (TopCat.of V))
        (openInjectiveConstantPlus R S V).obj (openInjectiveConstantAugmentation R S V) k).hom =
      (nativeHypercohomologyAnyReplacementIso R (TopCat.of O) (constantPlus R (TopCat.of O))
        (openInjectiveConstantPlus R S O).obj (openInjectiveConstantAugmentation R S O) k).hom ≫
      homologyMap (((nativeGlobalSections R (TopCat.of O)).mapHomologicalComplex (.up ℤ)).map
        (NestedOpenCochain.map R h (nativePlusInjectiveComplex R S (constantPlus R S)))) k ≫
      homologyMap (globalPushforwardComplexIso R (openInclusion h) (openInjectiveConstantPlus R S V).obj).hom k := by
  let f := openInclusion h
  let D := constantPlus R (TopCat.of V)
  let JO := openInjectiveConstantPlus R S O
  let JV := openInjectiveConstantPlus R S V
  let aO : constantPlus R (TopCat.of O) ⟶ JO := ObjectProperty.homMk (openInjectiveConstantAugmentation R S O)
  let aV : D ⟶ JV := ObjectProperty.homMk (openInjectiveConstantAugmentation R S V)
  let v := constantToDerivedDirectImage R f
  let I := nativePlusInjectiveComplex R S (constantPlus R S)
  let g := NestedOpenCochain.map R h I
  letI : JO.obj.IsKInjective := openInjectiveConstant_isKInjective R S O
  letI : JV.obj.IsKInjective := openInjectiveConstant_isKInjective R S V
  letI (i : ℤ) : Injective (JV.obj.X i) := codex_openInjective_degree R V i
  letI : QuasiIso aO.hom := openInjectiveConstantAugmentation_quasiIso R S O
  letI : QuasiIso aV.hom := openInjectiveConstantAugmentation_quasiIso R S V
  have hsquare : v.hom ≫ (DirectImageAlternativeReplacement.targetArrow R f D JV aV).hom = aO.hom ≫ g :=
    (DirectImageConstantReplacement.square R f JV aV).trans (codex_nested_augmentation R h)
  have hf := DirectImageAlternativeReplacement.formula R f (constantPlus R (TopCat.of O)) D JO JV aO aV v g hsquare k
  simpa only [ordinaryContinuousPullback,Category.assoc] using! hf

private theorem codex_ordinary_open_naturality (k : ℤ) :
    ordinaryContinuousPullback R (openInclusion h) k ≫ (ordinaryOpenInjectiveCohomologyIso R S V k).hom =
      (ordinaryOpenInjectiveCohomologyIso R S O k).hom ≫
        homologyMap (codex_eval_restriction R h (nativePlusInjectiveComplex R S (constantPlus R S))) k := by
  letI := openInjectiveConstant_isKInjective R S O
  letI := openInjectiveConstant_isKInjective R S V
  letI := openInjectiveConstantAugmentation_quasiIso R S O
  letI := openInjectiveConstantAugmentation_quasiIso R S V
  letI := nativeGlobalSectionsZeroCh04 R (TopCat.of O)
  have hf := codex_ordinary_open_formula R h k
  have hg0 :
      ((nativeGlobalSections R (TopCat.of O)).mapHomologicalComplex (.up ℤ)).map
          (NestedOpenCochain.map R h (nativePlusInjectiveComplex R S (constantPlus R S))) ≫
        (globalPushforwardComplexIso R (openInclusion h) (openInjectiveConstantPlus R S V).obj).hom ≫
        (openGlobalComplexIso R V (nativePlusInjectiveComplex R S (constantPlus R S))).hom =
      (openGlobalComplexIso R O (nativePlusInjectiveComplex R S (constantPlus R S))).hom ≫
        codex_eval_restriction R h (nativePlusInjectiveComplex R S (constantPlus R S)) := by
    simpa only [openInjectiveConstantPlus] using!
      codex_open_global_restriction R h (nativePlusInjectiveComplex R S (constantPlus R S))
  have hg := congrArg (fun m => homologyMap m k) hg0
  have hf' := congrArg (fun m => m ≫
    homologyMap (openGlobalComplexIso R V (nativePlusInjectiveComplex R S (constantPlus R S))).hom k) hf
  simp only [homologyMap_comp,Category.assoc] at hg
  simp only [Category.assoc] at hf'
  rw [hg] at hf'
  rw [codex_ordinary_open_hom R O k,codex_ordinary_open_hom R V k]
  simpa only [Category.assoc] using hf'

end CodexAIGCOpenInjectiveNaturalityProbe

section CodexAIGCDirectImageNaturalityProbe
variable (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T) {V O : Opens T} (h : V ≤ O)

private theorem codex_evaluate_directImage_naturality :
    codex_eval_restriction R h (derivedDirectImagePlus R f (constantPlus R S)).obj ≫
      (evaluateDirectImageComplexIso R f V).hom =
      (evaluateDirectImageComplexIso R f O).hom ≫
        codex_eval_restriction R (show Opens.comap f.hom V ≤ Opens.comap f.hom O from fun x hx => h hx)
          (nativePlusInjectiveComplex R S (constantPlus R S)) := by
  apply HomologicalComplex.hom_ext
  intro n
  change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
  rw [Category.comp_id,Category.id_comp]
  rfl

private theorem codex_local_directImage_naturality (k : ℤ) :
    ordinaryContinuousPullback R (openInclusion (show Opens.comap f.hom V ≤ Opens.comap f.hom O from fun x hx => h hx)) k ≫
      (localDirectImageInjectiveIso R f V k).hom =
      (localDirectImageInjectiveIso R f O k).hom ≫
        homologyMap (codex_eval_restriction R h (derivedDirectImagePlus R f (constantPlus R S)).obj) k := by
  let I := nativePlusInjectiveComplex R S (constantPlus R S)
  let J := (derivedDirectImagePlus R f (constantPlus R S)).obj
  let hp : Opens.comap f.hom V ≤ Opens.comap f.hom O := fun x hx => h hx
  let eO : (((evaluationSheafFunctor R T O).mapHomologicalComplex (.up ℤ)).obj J).homology k ≅
      (((evaluationSheafFunctor R S (Opens.comap f.hom O)).mapHomologicalComplex (.up ℤ)).obj I).homology k :=
    (homologyFunctor (ModuleCat R) (.up ℤ) k).mapIso (evaluateDirectImageComplexIso R f O)
  let eV : (((evaluationSheafFunctor R T V).mapHomologicalComplex (.up ℤ)).obj J).homology k ≅
      (((evaluationSheafFunctor R S (Opens.comap f.hom V)).mapHomologicalComplex (.up ℤ)).obj I).homology k :=
    (homologyFunctor (ModuleCat R) (.up ℤ) k).mapIso (evaluateDirectImageComplexIso R f V)
  let rI := homologyMap (codex_eval_restriction R hp I) k
  let rJ := homologyMap (codex_eval_restriction R h J) k
  have he := congrArg (fun m => homologyMap m k) (codex_evaluate_directImage_naturality R f h)
  simp only [homologyMap_comp] at he
  change rJ ≫ eV.hom = eO.hom ≫ rI at he
  have he' : rI ≫ eV.inv = eO.inv ≫ rJ := by
    apply (cancel_epi eO.hom).mp
    rw [← Category.assoc,← he,Category.assoc,eV.hom_inv_id,Category.comp_id,Iso.hom_inv_id_assoc]
  have hn := codex_ordinary_open_naturality R hp k
  have hn' := congrArg (fun m => m ≫ eV.inv) hn
  simp only [Category.assoc] at hn'
  rw [he'] at hn'
  simpa only [localDirectImageInjectiveIso,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    eO,eV,rI,rJ,hp,I,J] using hn'

private theorem codex_canonical_directImage_naturality (k : ℤ) (O V : (Opens T)ᵒᵖ) (u : O ⟶ V) :
    (localDirectImageCohomologyPresheaf R f k).map u ≫
      ((localDirectImageInjectiveIso R f V.unop k).hom ≫
        evaluationHomologyComparison R T V.unop (derivedDirectImagePlus R f (constantPlus R S)).obj k) =
      ((localDirectImageInjectiveIso R f O.unop k).hom ≫
        evaluationHomologyComparison R T O.unop (derivedDirectImagePlus R f (constantPlus R S)).obj k) ≫
          ((derivedDirectImagePlus R f (constantPlus R S)).obj.homology k).obj.map u := by
  let h : V.unop ≤ O.unop := leOfHom u.unop
  have hn := codex_local_directImage_naturality R f h k
  have hc := codex_eval_homology_restriction R h (derivedDirectImagePlus R f (constantPlus R S)).obj k
  change (localDirectImageCohomologyPresheaf R f k).map u ≫
    (localDirectImageInjectiveIso R f V.unop k).hom =
    (localDirectImageInjectiveIso R f O.unop k).hom ≫
      homologyMap (codex_eval_restriction R h (derivedDirectImagePlus R f (constantPlus R S)).obj) k at hn
  change homologyMap (codex_eval_restriction R h (derivedDirectImagePlus R f (constantPlus R S)).obj) k ≫
    evaluationHomologyComparison R T V.unop (derivedDirectImagePlus R f (constantPlus R S)).obj k =
    evaluationHomologyComparison R T O.unop (derivedDirectImagePlus R f (constantPlus R S)).obj k ≫
      ((derivedDirectImagePlus R f (constantPlus R S)).obj.homology k).obj.map u at hc
  rw [← Category.assoc,hn,Category.assoc,hc,← Category.assoc]

end CodexAIGCDirectImageNaturalityProbe

private def canonicalDirectImageCohomologyPresheafMap (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) (k : ℤ) :
    localDirectImageCohomologyPresheaf R f k ⟶
      (((derivedDirectImagePlus R f (constantPlus R S)).obj.homology k).obj) where
  app O := (localDirectImageInjectiveIso R f O.unop k).hom ≫
    evaluationHomologyComparison R T O.unop
      (derivedDirectImagePlus R f (constantPlus R S)).obj k
  naturality := by
    intro O V u
    exact codex_canonical_directImage_naturality R f k O V u

private def canonicalDirectImageCohomologyMap (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) (k : ℤ) :
    localDirectImageCohomologySheaf R f k ⟶
      (derivedDirectImagePlus R f (constantPlus R S)).obj.homology k :=
  ((sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat R)).homEquiv
    (localDirectImageCohomologyPresheaf R f k)
      ((derivedDirectImagePlus R f (constantPlus R S)).obj.homology k)).symm
        (canonicalDirectImageCohomologyPresheafMap R f k)

section CodexLocalCyclesPresentation
variable (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)

private theorem codex_eval_toCycles (C : Complex R T) (U : Opens T) (k : ℤ) :
    (((evaluationSheafFunctor R T U).mapHomologicalComplex (.up ℤ)).obj C).toCycles (k-1) k ≫
      (evaluationCyclesIso R T U C k).hom =
      (evaluationSheafFunctor R T U).map (C.toCycles (k-1) k) := by
  let F := evaluationSheafFunctor R T U
  letI : PreservesLimits F := by dsimp [F,evaluationSheafFunctor]; infer_instance
  have he := (Classical.choose_spec (exists_evaluationCyclesIso R T U C k)).1
  change (evaluationCyclesIso R T U C k).hom ≫ _ = _ at he
  apply (cancel_mono (F.map (C.iCycles k))).mp
  rw [Category.assoc,he,HomologicalComplex.toCycles_i,← F.map_comp,HomologicalComplex.toCycles_i]
  rfl

private def codex_localCyclesComponent (k : ℤ) (U : Opens T) :
    (((derivedDirectImagePlus R f (constantPlus R S)).obj.cycles k).obj.obj (op U)) ⟶
      (localDirectImageCohomologyPresheaf R f k).obj (op U) :=
  (evaluationCyclesIso R T U (derivedDirectImagePlus R f (constantPlus R S)).obj k).inv ≫
    (((evaluationSheafFunctor R T U).mapHomologicalComplex (.up ℤ)).obj
      (derivedDirectImagePlus R f (constantPlus R S)).obj).homologyπ k ≫
    (localDirectImageInjectiveIso R f U k).inv

private theorem codex_localCyclesComponent_naturality (k : ℤ) (O V : (Opens T)ᵒᵖ) (u : O ⟶ V) :
    ((derivedDirectImagePlus R f (constantPlus R S)).obj.cycles k).obj.map u ≫
      codex_localCyclesComponent R f k V.unop =
      codex_localCyclesComponent R f k O.unop ≫ (localDirectImageCohomologyPresheaf R f k).map u := by
  let C := (derivedDirectImagePlus R f (constantPlus R S)).obj
  let P := localDirectImageCohomologyPresheaf R f k
  let h : V.unop ≤ O.unop := leOfHom u.unop
  let KO := ((evaluationSheafFunctor R T O.unop).mapHomologicalComplex (.up ℤ)).obj C
  let KV := ((evaluationSheafFunctor R T V.unop).mapHomologicalComplex (.up ℤ)).obj C
  let r : KO ⟶ KV := codex_eval_restriction R h C
  let eO : KO.cycles k ≅ (C.cycles k).obj.obj O := evaluationCyclesIso R T O.unop C k
  let eV : KV.cycles k ≅ (C.cycles k).obj.obj V := evaluationCyclesIso R T V.unop C k
  let aO : P.obj O ≅ KO.homology k := localDirectImageInjectiveIso R f O.unop k
  let aV : P.obj V ≅ KV.homology k := localDirectImageInjectiveIso R f V.unop k
  have hc := codex_eval_cycles_restriction R h C k
  change cyclesMap r k ≫ eV.hom = eO.hom ≫ (C.cycles k).obj.map u at hc
  have hc' : (C.cycles k).obj.map u ≫ eV.inv = eO.inv ≫ cyclesMap r k := by
    apply (cancel_epi eO.hom).mp
    rw [← Category.assoc,← hc,Category.assoc,eV.hom_inv_id,Category.comp_id,Iso.hom_inv_id_assoc]
  have ha := codex_local_directImage_naturality R f h k
  change P.map u ≫ aV.hom = aO.hom ≫ homologyMap r k at ha
  have ha' : homologyMap r k ≫ aV.inv = aO.inv ≫ P.map u := by
    apply (cancel_epi aO.hom).mp
    rw [← Category.assoc,← ha,Category.assoc,aV.hom_inv_id,Category.comp_id,Iso.hom_inv_id_assoc]
  change (C.cycles k).obj.map u ≫ (eV.inv ≫ KV.homologyπ k ≫ aV.inv) =
    (eO.inv ≫ KO.homologyπ k ≫ aO.inv) ≫ P.map u
  simp only [Category.assoc]
  rw [reassoc_of% hc',← HomologicalComplex.homologyπ_naturality_assoc,ha']

private def codex_localCyclesProjection (k : ℤ) :
    ((derivedDirectImagePlus R f (constantPlus R S)).obj.cycles k).obj ⟶
      localDirectImageCohomologyPresheaf R f k where
  app U := codex_localCyclesComponent R f k U.unop
  naturality := codex_localCyclesComponent_naturality R f k

private theorem codex_localCyclesProjection_comp (k : ℤ) :
    codex_localCyclesProjection R f k ≫ canonicalDirectImageCohomologyPresheafMap R f k =
      ((derivedDirectImagePlus R f (constantPlus R S)).obj.homologyπ k).hom := by
  apply NatTrans.ext
  funext O
  let C := (derivedDirectImagePlus R f (constantPlus R S)).obj
  let K := ((evaluationSheafFunctor R T O.unop).mapHomologicalComplex (.up ℤ)).obj C
  let e : K.cycles k ≅ (C.cycles k).obj.obj O := evaluationCyclesIso R T O.unop C k
  let a : (localDirectImageCohomologyPresheaf R f k).obj O ≅ K.homology k :=
    localDirectImageInjectiveIso R f O.unop k
  have he := (Classical.choose_spec (exists_evaluationHomologyComparison R T O.unop C k)).1
  change K.homologyπ k ≫ evaluationHomologyComparison R T O.unop C k =
    e.hom ≫ (C.homologyπ k).hom.app O at he
  change (e.inv ≫ K.homologyπ k ≫ a.inv) ≫
    (a.hom ≫ evaluationHomologyComparison R T O.unop C k) = (C.homologyπ k).hom.app O
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  rw [he,Iso.inv_hom_id_assoc]

private theorem codex_localCyclesProjection_zero (k : ℤ) :
    ((derivedDirectImagePlus R f (constantPlus R S)).obj.toCycles (k-1) k).hom ≫
      codex_localCyclesProjection R f k = 0 := by
  apply NatTrans.ext
  funext O
  let C := (derivedDirectImagePlus R f (constantPlus R S)).obj
  let K := ((evaluationSheafFunctor R T O.unop).mapHomologicalComplex (.up ℤ)).obj C
  let e : K.cycles k ≅ (C.cycles k).obj.obj O := evaluationCyclesIso R T O.unop C k
  let a : (localDirectImageCohomologyPresheaf R f k).obj O ≅ K.homology k :=
    localDirectImageInjectiveIso R f O.unop k
  have hc := codex_eval_toCycles R C O.unop k
  change K.toCycles (k-1) k ≫ e.hom = (C.toCycles (k-1) k).hom.app O at hc
  change (C.toCycles (k-1) k).hom.app O ≫ (e.inv ≫ K.homologyπ k ≫ a.inv) = 0
  rw [← hc]
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  rw [← Category.assoc,HomologicalComplex.toCycles_comp_homologyπ,zero_comp]

private def codex_localCyclesProjection_isCokernel_at (k : ℤ) (U : (Opens T)ᵒᵖ) :
    IsColimit (CokernelCofork.ofπ ((codex_localCyclesProjection R f k).app U)
      (show ((derivedDirectImagePlus R f (constantPlus R S)).obj.toCycles (k-1) k).hom.app U ≫
        (codex_localCyclesProjection R f k).app U = 0 from
        NatTrans.congr_app (codex_localCyclesProjection_zero R f k) U)) := by
  let C := (derivedDirectImagePlus R f (constantPlus R S)).obj
  let K := ((evaluationSheafFunctor R T U.unop).mapHomologicalComplex (.up ℤ)).obj C
  let e : K.cycles k ≅ (C.cycles k).obj.obj U := evaluationCyclesIso R T U.unop C k
  let a : (localDirectImageCohomologyPresheaf R f k).obj U ≅ K.homology k :=
    localDirectImageInjectiveIso R f U.unop k
  have hc := codex_eval_toCycles R C U.unop k
  change K.toCycles (k-1) k ≫ e.hom = (C.toCycles (k-1) k).hom.app U at hc
  have hw : (C.toCycles (k-1) k).hom.app U ≫ (e.inv ≫ K.homologyπ k ≫ a.inv) = 0 :=
    NatTrans.congr_app (codex_localCyclesProjection_zero R f k) U
  change IsColimit (CokernelCofork.ofπ (e.inv ≫ K.homologyπ k ≫ a.inv) hw)
  exact CokernelIsoPresentation.presentation (K.toCycles (k-1) k) (K.homologyπ k)
    (K.toCycles_comp_homologyπ (k-1) k) (K.homologyIsCokernel (k-1) k (by simp))
    e a.symm ((C.toCycles (k-1) k).hom.app U) hc hw

private def codex_localCyclesProjection_isCokernel (k : ℤ) :
    IsColimit (CokernelCofork.ofπ (codex_localCyclesProjection R f k)
      (codex_localCyclesProjection_zero R f k)) := by
  apply evaluationJointlyReflectsColimits
  intro U
  exact (isColimitMapCoconeCoforkEquiv' ((evaluation (Opens T)ᵒᵖ (ModuleCat R)).obj U)
    (codex_localCyclesProjection_zero R f k)).symm (codex_localCyclesProjection_isCokernel_at R f k U)

end CodexLocalCyclesPresentation

private theorem canonicalDirectImageCohomologyMap_isIso (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) (k : ℤ) :
    IsIso (canonicalDirectImageCohomologyMap R f k) := by
  let C := (derivedDirectImagePlus R f (constantPlus R S)).obj
  let F := sheafToPresheaf (Opens.grothendieckTopology T) (ModuleCat R)
  let L := presheafToSheaf (Opens.grothendieckTopology T) (ModuleCat R)
  let adj := sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat R)
  letI : F.Additive := Functor.additive_of_preserves_binary_products F
  letI : L.Additive := Functor.additive_of_preserves_binary_products L
  let u := C.toCycles (k-1) k
  let p := C.homologyπ k
  have w : u ≫ p = 0 := C.toCycles_comp_homologyπ (k-1) k
  let P := localDirectImageCohomologyPresheaf R f k
  let r := codex_localCyclesProjection R f k
  have wr : F.map u ≫ r = 0 := codex_localCyclesProjection_zero R f k
  have hr : IsColimit (CokernelCofork.ofπ r wr) := codex_localCyclesProjection_isCokernel R f k
  have normalized : r ≫ canonicalDirectImageCohomologyPresheafMap R f k = F.map p :=
    codex_localCyclesProjection_comp R f k
  change IsIso ((adj.homEquiv P (C.homology k)).symm (canonicalDirectImageCohomologyPresheafMap R f k))
  exact ReflectorCokernelComparison.isIso L F adj u p w
    (C.homologyIsCokernel (k-1) k (by simp)) P r wr hr
    (canonicalDirectImageCohomologyPresheafMap R f k) normalized


private def canonicalDirectImageCohomologyIso (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) (k : ℤ) := by
  letI := canonicalDirectImageCohomologyMap_isIso R f k
  exact asIso (canonicalDirectImageCohomologyMap R f k)


/-- The local presheaf here is definitionally the actual continuous-pullback
presheaf, reconstructed below the original declaration to avoid an import cycle. -/
def iso (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T) (k : ℤ) :
    (presheafToSheaf (Opens.grothendieckTopology T) (ModuleCat R)).obj
      (localDirectImageCohomologyPresheaf R f k) ≅
    (HomologicalComplex.homologyFunctor (ModuleSheaf R T) (.up ℤ) k).obj
      (derivedDirectImagePlus R f (constantPlus R S)).obj :=
  canonicalDirectImageCohomologyIso R f k

end CodexAIGC.LocalDirectImageModel
