import CodexAIGCPetersSteenbrinkCh04Sec04Statements
import CodexAIGCSingleDegreeChainMap
import CodexAIGCDirectImageIdentity
import CodexAIGCKInjectiveLift
import CodexAIGCDirectImageComposition
import CodexAIGCDirectImageRepresentative
import CodexAIGCNormalizedConstantComposition
import CodexAIGCSheafifiedStalkDesc
import CodexAIGCLocalDirectImageModel
import CodexAIGCSmoothNativePullback

/-! Reuse of ordinary constant-sheaf cohomology: canonical continuous pullbacks,
the sheafified local cohomology model of R^k f_*, and its actual edge map.
No cohomology groups are replaced by free named carriers. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients

theorem exists_constantDirectImageUnit (R : Type) [CommRing R]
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

def constantDirectImageUnit (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T) :=
  Classical.choose (exists_constantDirectImageUnit R f)

theorem exists_constantDirectImageComplex (R : Type) [CommRing R]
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

def constantToDerivedDirectImage (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) :
    constantPlus R T ⟶ derivedDirectImagePlus R f (constantPlus R S) :=
  ⟨Classical.choose (exists_constantDirectImageComplex R f) ≫
    directImageToDerived R f (constantPlus R S)⟩

def ordinaryContinuousPullback (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) (k : ℤ) :
    ordinaryCohomology R T k ⟶ ordinaryCohomology R S k :=
  (hypercohomologyComparisonFunctor T R k).map (constantToDerivedDirectImage R f) ≫
    (derivedDirectImageHyperIso R f (constantPlus R S) k).hom

theorem ordinaryContinuousPullback_id (R : Type) [CommRing R] (T : TopCat) (k : ℤ) :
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

theorem ordinaryContinuousPullback_comp (R : Type) [CommRing R]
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

/-- Compatibility with the existing analytic de Rham normalized rational map. -/
theorem continuousPullback_analytic (X Y : AnalyticManifold)
    (f : X.space ⟶ Y.space) (hf : IsHolomorphicMap X Y f) (k : ℕ) :
    (ordinaryContinuousPullback ℚ f k).hom = cohomologyPullbackQ X Y f hf k := by
  apply (Classical.choose_spec (exists_cohomologyPullbackQ X Y f hf k)).2
  intro x
  have hn := CoefficientContinuousCore.adjoint_naturality (algebraMap ℚ ℂ)
    (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := ℚ)) f (k : ℤ)
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit] at hn
  have hn' : CoefficientContinuousCore.pullback ℚ f k ≫ ModuleCat.ofHom (ordinaryRationalInclusion X.space k) =
      ModuleCat.ofHom (ordinaryRationalInclusion Y.space k) ≫
        (ModuleCat.restrictScalars (algebraMap ℚ ℂ)).map (CoefficientContinuousCore.pullback ℂ f k) := hn
  have hx := ConcreteCategory.congr_hom hn' x
  change ordinaryRationalInclusion X.space k ((CoefficientContinuousCore.pullback ℚ f k) x) =
    (CoefficientContinuousCore.pullback ℂ f k).hom (ordinaryRationalInclusion Y.space k x) at hx
  change ordinaryRationalInclusion X.space k ((CoefficientContinuousCore.pullback ℚ f k) x) =
    cohomologyPullbackComplex X Y f hf k (ordinaryRationalInclusion Y.space k x)
  rw [SmoothNativePullback.complex_identification f hf k] at hx
  exact hx

def homeomorphismCohomologyIso (R : Type) [CommRing R]
    {S T : TopCat} (e : S ≃ₜ T) (k : ℤ) :
    ordinaryCohomology R T k ≅ ordinaryCohomology R S k where
  hom := ordinaryContinuousPullback R (TopCat.ofHom ⟨e,e.continuous⟩) k
  inv := ordinaryContinuousPullback R (TopCat.ofHom ⟨e.symm,e.symm.continuous⟩) k
  hom_inv_id := by
    rw [← ordinaryContinuousPullback_comp]
    have h : (TopCat.ofHom ⟨e.symm,e.symm.continuous⟩) ≫
        (TopCat.ofHom ⟨e,e.continuous⟩) = 𝟙 T := by
      ext x
      exact e.apply_symm_apply x
    rw [h,ordinaryContinuousPullback_id]
  inv_hom_id := by
    rw [← ordinaryContinuousPullback_comp]
    have h : (TopCat.ofHom ⟨e,e.continuous⟩) ≫
        (TopCat.ofHom ⟨e.symm,e.symm.continuous⟩) = 𝟙 S := by
      ext x
      exact e.symm_apply_apply x
    rw [h,ordinaryContinuousPullback_id]

def openInclusion {T : TopCat} {V W : Opens T} (h : V ≤ W) :
    TopCat.of V ⟶ TopCat.of W :=
  TopCat.ofHom ⟨fun x => ⟨x.val,h x.property⟩,by fun_prop⟩

def localDirectImageCohomologyPresheaf (R : Type) [CommRing R]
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

def localDirectImageCohomologySheaf (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) (k : ℤ) : ModuleSheaf R T :=
  (presheafToSheaf (Opens.grothendieckTopology T) (ModuleCat R)).obj
    (localDirectImageCohomologyPresheaf R f k)

def localDirectImageCohomologyUnit (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) (k : ℤ) :
    localDirectImageCohomologyPresheaf R f k ⟶
      (localDirectImageCohomologySheaf R f k).obj :=
  (sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat R)).unit.app _

/-- Comparison with the existing native derived direct image; these are
two models of the same actual derived cohomology sheaf. -/
theorem localDirectImageCohomology_native (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) (k : ℤ) :
    Nonempty (localDirectImageCohomologySheaf R f k ≅
      (HomologicalComplex.homologyFunctor (ModuleSheaf R T) (.up ℤ) k).obj
        (derivedDirectImagePlus R f (constantPlus R S)).obj) := by
  exact ⟨CodexAIGC.LocalDirectImageModel.iso R f k⟩

def preimageTopHomeomorphism {S T : TopCat} (f : S ⟶ T) :
    S ≃ₜ (Opens.comap f.hom (⊤ : Opens T)) where
  toFun x := ⟨x,by simp⟩
  invFun := Subtype.val
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_subtype_val

/-- The actual edge is the unit of sheafification on the full inverse image,
after its canonical identification with the source space. -/
def lerayEdge (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (k : ℤ) :
    ordinaryCohomology R S k ⟶
      (localDirectImageCohomologySheaf R f k).obj.obj (op ⊤) :=
  (homeomorphismCohomologyIso R (preimageTopHomeomorphism f) k).inv ≫
    (localDirectImageCohomologyUnit R f k).app (op ⊤)

def topologicalFiber {S T : TopCat} (f : S ⟶ T) (s : T) : TopCat :=
  TopCat.of {x : S | f x=s}

def fiberInclusion {S T : TopCat} (f : S ⟶ T) (s : T) :
    topologicalFiber f s ⟶ S :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

def fiberToOpenPreimage {S T : TopCat} (f : S ⟶ T) (s : T)
    (V : Opens T) (hs : s ∈ V) :
    topologicalFiber f s ⟶ TopCat.of (Opens.comap f.hom V) :=
  TopCat.ofHom ⟨fun x => ⟨x.val,by
    change f x.val ∈ V
    rw [x.property]
    exact hs⟩,
    by fun_prop⟩

/-- Universal property of the actual stalk: every neighborhood cohomology
class is sent to its restriction to the fiber. -/
theorem exists_stalkFiberComparison (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) (s : T) (k : ℤ) :
    ∃! u : moduleSheafStalk R (localDirectImageCohomologySheaf R f k) s ⟶
      ordinaryCohomology R (topologicalFiber f s) k,
      ∀ (V : Opens T) (hs : s ∈ V)
        (a : (localDirectImageCohomologyPresheaf R f k).obj (op V)),
        u (((TopCat.Presheaf.germ (localDirectImageCohomologySheaf R f k).obj
          V s hs).hom)
            ((((localDirectImageCohomologyUnit R f k).app (op V)).hom a))) =
          (ordinaryContinuousPullback R (fiberToOpenPreimage f s V hs) k) a := by
  let P := localDirectImageCohomologyPresheaf R f k
  let M := ordinaryCohomology R (topologicalFiber f s) k
  let a : ∀ (V : Opens T), s ∈ V → (P.obj (op V) ⟶ M) :=
    fun V hs => ordinaryContinuousPullback R (fiberToOpenPreimage f s V hs) k
  have ha (V W : Opens T) (hs : s ∈ V) (h : V ≤ W) :
      P.map (homOfLE h).op ≫ a V hs = a W (h hs) := by
    change ordinaryContinuousPullback R
      (openInclusion (T := S) (V := Opens.comap f.hom V)
        (W := Opens.comap f.hom W) (fun _ hx => h hx)) k ≫
      ordinaryContinuousPullback R (fiberToOpenPreimage f s V hs) k =
        ordinaryContinuousPullback R (fiberToOpenPreimage f s W (h hs)) k
    rw [← ordinaryContinuousPullback_comp]
    have hc : fiberToOpenPreimage f s V hs ≫
        openInclusion (T := S) (V := Opens.comap f.hom V)
          (W := Opens.comap f.hom W) (fun _ hx => h hx) =
        fiberToOpenPreimage f s W (h hs) := by
      ext x
      rfl
    rw [hc]
  obtain ⟨u,hu,huniq⟩ := CodexAIGC.SheafifiedStalkDesc.exists_unique R T P s M a ha
  refine ⟨u,?_,?_⟩
  · intro V hs x
    exact ConcreteCategory.congr_hom (hu V hs) x
  · intro v hv
    apply huniq
    intro V hs
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact hv V hs x

def stalkFiberComparison (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) (s : T) (k : ℤ) :=
  Classical.choose (exists_stalkFiberComparison R f s k)

theorem properBaseChange_ordinary {X Y : SmoothVariety} (f : VarietyMorphism X Y)
    (hf : AlgebraicGeometry.IsProper f.algebraic) (s : Y.analytic.space) (k : ℤ) :
    IsIso (stalkFiberComparison ℚ f.analyticMap s k) := by sorry

theorem lerayEdge_fiber (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (s : T) (k : ℤ) (a : ordinaryCohomology R S k) :
    stalkFiberComparison R f s k
      (((TopCat.Presheaf.germ (localDirectImageCohomologySheaf R f k).obj
        ⊤ s (by simp)).hom) (lerayEdge R f k a)) =
      ordinaryContinuousPullback R (fiberInclusion f s) k a := by
  let e := preimageTopHomeomorphism f
  let j := fiberToOpenPreimage f s (⊤ : Opens T) (by simp)
  have hc : j ≫ TopCat.ofHom ⟨e.symm,e.symm.continuous⟩ = fiberInclusion f s := by
    ext x
    rfl
  have hm := ordinaryContinuousPullback_comp R j (TopCat.ofHom ⟨e.symm,e.symm.continuous⟩) k
  rw [hc] at hm
  have hu := (Classical.choose_spec (exists_stalkFiberComparison R f s k)).1
    (⊤ : Opens T) (by simp) ((homeomorphismCohomologyIso R e k).inv a)
  calc
    _ = ordinaryContinuousPullback R j k ((homeomorphismCohomologyIso R e k).inv a) := hu
    _ = ordinaryContinuousPullback R (fiberInclusion f s) k a :=
      ConcreteCategory.congr_hom hm.symm a

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
