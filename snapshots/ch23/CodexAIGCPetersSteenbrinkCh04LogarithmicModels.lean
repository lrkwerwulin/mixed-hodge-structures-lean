import CodexAIGCClosedSingleDegreeChainMap
import CodexAIGCNativeGodementObjectComputation
import CodexAIGCPetersSteenbrinkCh04Sec01Statements
import CodexAIGCNativeGodementResolutionComplex
import CodexAIGCNativeGodementAugmentationNaturality
import CodexAIGCPetersSteenbrinkCh04HolomorphicMaps

/-!
The logarithmic models and pullback on cochains used in Chapters IV and V.
These definitions precede the cohomology, residue and independence proofs.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData

/-- The actual termwise direct image of a sheaf complex. -/
def directImageComplex (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)
    (C : CochainComplex (ModuleSheaf R S) ℤ) :
    CochainComplex (ModuleSheaf R T) ℤ :=
  let F : ModuleSheaf R S ⥤ ModuleSheaf R T := TopCat.Sheaf.pushforward (ModuleCat R) f
  letI : F.IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isRightAdjoint
  CochainComplex.of (fun n => F.obj (C.X n))
    (fun n => F.map (C.d n (n+1))) (by
      intro n
      rw [← F.map_comp, C.d_comp_d, F.map_zero])

def directImageComplexMap (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)
    {C E : CochainComplex (ModuleSheaf R S) ℤ} (u : C ⟶ E) :
    directImageComplex R f C ⟶ directImageComplex R f E :=
  CochainComplex.ofHom (fun n =>
    (TopCat.Sheaf.pushforward (ModuleCat R) f).map (u.f n)) (by
      intro n
      simpa only [directImageComplex, CochainComplex.of_d, Functor.map_comp] using
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).congr_map (u.comm n (n+1))))

theorem exists_canonicalWeight {R : Type} [CommRing R] {T : TopCat}
    (C : Complex R T) :
    ∃ W : Increasing R T C, ∀ m, W.step m = canonicalSubcomplex C m := by
  have h (m : ℤ) := Classical.choose_spec (exists_canonicalSubcomplex C m)
  let W : Increasing R T C :=
    { step := canonicalSubcomplex C
      monotone := by
        intro a b hab
        exact CodexAIGC.SubcomplexOfDegreeSubobjects.canonical_mono a b hab
          (canonicalSubcomplex C a) (canonicalSubcomplex C b) (h a) (h b)
      degree_lower := by
        intro n
        exact ⟨n-1, (h (n-1) n).2.2 (by omega)⟩
      degree_upper := by
        intro n
        exact ⟨n+1, (h (n+1) n).1 (by omega)⟩ }
  exact ⟨W, fun _ => rfl⟩

def canonicalWeight {R : Type} [CommRing R] {T : TopCat} (C : Complex R T) :
    Increasing R T C := Classical.choose (exists_canonicalWeight C)

def canonicalFiltered {R : Type} [CommRing R] {T : TopCat}
    (C : CochainComplex.Plus (ModuleSheaf R T)) : BoundedFiltered R T where
  complex := C.obj
  boundedBelow := C.property
  weight := canonicalWeight C.obj

def godementConstantNat (R : Type) [CommRing R] (T : TopCat) :
    CochainComplex (ModuleSheaf R T) ℕ :=
  (NativeGodement.resolutionFunctor R T).obj (constantSheaf R T)

def godementDirectImageConstant (R : Type) [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : Complex R X.space :=
  directImageComplex R D.inclusion
    (extendNat (godementConstantNat R (TopCat.of D.openComplement)))

theorem godementDirectImageConstant_bounded (R : Type) [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    ∃ n : ℤ, (godementDirectImageConstant R D).IsStrictlyGE n := by
  refine ⟨0, (CochainComplex.isStrictlyGE_iff _ _).2 ?_⟩
  intro i hi
  letI : CochainComplex.IsStrictlyGE
      (extendNat (godementConstantNat R (TopCat.of D.openComplement))) 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyGE
      ((godementConstantNat R (TopCat.of D.openComplement)).extend ComplexShape.embeddingUpNat) 0)
  let F : ModuleSheaf R (TopCat.of D.openComplement) ⥤ ModuleSheaf R X.space :=
    TopCat.Sheaf.pushforward (ModuleCat R) D.inclusion
  letI : F.IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) D.inclusion).isRightAdjoint
  exact F.map_isZero
    ((extendNat (godementConstantNat R (TopCat.of D.openComplement))).isZero_of_isStrictlyGE
      0 i hi)

def godementDirectImagePlus (R : Type) [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    CochainComplex.Plus (ModuleSheaf R X.space) :=
  ⟨godementDirectImageConstant R D, godementDirectImageConstant_bounded R D⟩

def godementTermIso (R : Type) [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (q : ℕ) :
    (godementDirectImageConstant R D).X q ≅
      (TopCat.Sheaf.pushforward (ModuleCat R) D.inclusion).obj
        ((godementConstantNat R (TopCat.of D.openComplement)).X q) :=
  (TopCat.Sheaf.pushforward (ModuleCat R) D.inclusion).mapIso
    ((godementConstantNat R (TopCat.of D.openComplement)).extendXIso
      ComplexShape.embeddingUpNat rfl)

def logSectionUnit {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    logFormPresheaf D p ⟶ (logarithmicFormSheaf D p).obj :=
  (sheafificationAdjunction (Opens.grothendieckTopology X.space)
    (ModuleCat ℂ)).unit.app (logFormPresheaf D p)

structure BoundaryCompatibleLogPairMap {U V : SmoothVariety}
    (C : GoodCompactification U) (E : GoodCompactification V) where
  map : E.ambient.analytic.space ⟶ C.ambient.analytic.space
  holomorphic : IsHolomorphicMap E.ambient.analytic C.ambient.analytic map
  boundary : map ⁻¹' C.divisor.analytic.support ⊆ E.divisor.analytic.support

def BoundaryLogPullbackLaw {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : BoundaryCompatibleLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ)
    (L : LogarithmicForm C.divisor.analytic O p →ₗ[ℂ]
      LogarithmicForm E.divisor.analytic (Opens.comap P.map.hom O) p) : Prop :=
  ∀ a (e : Chart E.ambient.analytic) (g : Chart C.ambient.analytic)
    (y : E.ambient.analytic.space),
    y ∈ Opens.comap P.map.hom O → y ∈ E.divisor.analytic.openComplement →
    y ∈ e.val.source → P.map y ∈ g.val.source →
    ∀ v : Fin p → Coordinates E.ambient.analytic,
      (L a).val.val e (e.val y) v =
        a.val.val g (g.val (P.map y))
          (fun j => fderiv ℂ (fun z => g.val (P.map (e.val.symm z))) (e.val y) (v j))

theorem exists_boundaryLogPullbackSections {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : BoundaryCompatibleLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ) :
    ∃! L : LogarithmicForm C.divisor.analytic O p →ₗ[ℂ]
      LogarithmicForm E.divisor.analytic (Opens.comap P.map.hom O) p,
      BoundaryLogPullbackLaw P O p L := by sorry

def boundaryLogPullbackSections {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : BoundaryCompatibleLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ) :=
  Classical.choose (exists_boundaryLogPullbackSections P O p)

theorem exists_boundaryLogPullbackMap {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : BoundaryCompatibleLogPairMap C E) :
    ∃! r : logarithmicDeRham C.divisor.analytic ⟶
      directImageComplex ℂ P.map (logarithmicDeRham E.divisor.analytic),
      ∀ (p : ℕ) (O : Opens C.ambient.analytic.space) (a : LogarithmicForm C.divisor.analytic O p),
        ((((logarithmicTermIso C.divisor.analytic p).inv ≫ r.f p ≫
          (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).map
            (logarithmicTermIso E.divisor.analytic p).hom).hom.app (op O)).hom)
          (((logSectionUnit C.divisor.analytic p).app (op O)).hom a) =
        (((logSectionUnit E.divisor.analytic p).app
          (op (Opens.comap P.map.hom O))).hom (boundaryLogPullbackSections P O p a)) := by sorry

def boundaryLogPullbackMap {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : BoundaryCompatibleLogPairMap C E) :=
  Classical.choose (exists_boundaryLogPullbackMap P)

/-- Genuine Rf_* using the already constructed native bounded-below
injective replacement; no derived functor output is postulated as input. -/
def derivedDirectImageComplex (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)
    (C : CochainComplex.Plus (ModuleSheaf R S)) :
    CochainComplex (ModuleSheaf R T) ℤ :=
  directImageComplex R f (nativePlusInjectiveComplex R S C)

def directImageToDerived (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)
    (C : CochainComplex.Plus (ModuleSheaf R S)) :
    directImageComplex R f C.obj ⟶ derivedDirectImageComplex R f C :=
  directImageComplexMap R f
    (nativeComplexInjectiveReplacementι R S C.obj (nativePlusLowerBound R S C))

theorem derivedDirectImage_bounded (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (C : CochainComplex.Plus (ModuleSheaf R S)) :
    ∃ n : ℤ, (derivedDirectImageComplex R f C).IsStrictlyGE n := by
  refine ⟨nativePlusLowerBound R S C - 1,
    (CochainComplex.isStrictlyGE_iff _ _).2 ?_⟩
  intro i hi
  exact (TopCat.Sheaf.pushforward (ModuleCat R) f).map_isZero
    ((nativePlusInjectiveComplex R S C).isZero_of_isStrictlyGE
      (nativePlusLowerBound R S C - 1) i hi)

def derivedDirectImagePlus (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (C : CochainComplex.Plus (ModuleSheaf R S)) :
    CochainComplex.Plus (ModuleSheaf R T) :=
  ⟨derivedDirectImageComplex R f C, derivedDirectImage_bounded R f C⟩

theorem exists_godementConstantAugmentation (R : Type) [CommRing R] (T : TopCat) :
    ∃! a : constantComplex R T ⟶ extendNat (godementConstantNat R T),
      a.f 0 =
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf R T)).hom ≫
          (NativeGodement.augmentation R T).app (constantSheaf R T) ≫
            ((godementConstantNat R T).extendXIso ComplexShape.embeddingUpNat
              (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)).inv := by
  let M := constantSheaf R T
  let K := godementConstantNat R T
  let u := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom ≫
    (NativeGodement.augmentation R T).app M ≫
      (K.extendXIso ComplexShape.embeddingUpNat (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)).inv
  apply CodexAIGC.ClosedSingleDegreeChainMap.exists_map M (extendNat K) u
  have hz : (NativeGodement.augmentation R T).app M ≫ K.d 0 1 = 0 := by
    change (NativeGodement.augmentation R T).app M ≫
      ((NativeGodement.quotientProjection R T).app M ≫
        (NativeGodement.augmentation R T).app ((NativeGodement.quotientFunctor R T).obj M)) = 0
    rw [← Category.assoc]
    have h := NatTrans.congr_app (cokernel.condition (NativeGodement.augmentation R T)) M
    change (NativeGodement.augmentation R T).app M ≫
      (NativeGodement.quotientProjection R T).app M = 0 at h
    rw [h, zero_comp]
  change u ≫ (K.extend ComplexShape.embeddingUpNat).d 0 1 = 0
  rw [K.extend_d_eq ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)
    (show ComplexShape.embeddingUpNat.f 1 = (1 : ℤ) from rfl)]
  dsimp [u]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc ((NativeGodement.augmentation R T).app M), hz, zero_comp, comp_zero]

def godementConstantAugmentation (R : Type) [CommRing R] (T : TopCat) :=
  Classical.choose (exists_godementConstantAugmentation R T)

theorem godementConstant_bounded (R : Type) [CommRing R] (T : TopCat) :
    ∃ n : ℤ, (extendNat (godementConstantNat R T)).IsStrictlyGE n := by
  exact ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE
    ((godementConstantNat R T).extend ComplexShape.embeddingUpNat) 0)⟩

def godementConstantPlus (R : Type) [CommRing R] (T : TopCat) :
    CochainComplex.Plus (ModuleSheaf R T) :=
  ⟨extendNat (godementConstantNat R T), godementConstant_bounded R T⟩

def constantsToGodementPlus (R : Type) [CommRing R] (T : TopCat) :
    constantPlus R T ⟶ godementConstantPlus R T := ⟨godementConstantAugmentation R T⟩

theorem constantsToGodement_quasiIso (R : Type) [CommRing R] (T : TopCat) :
    QuasiIso (constantsToGodementPlus R T).hom := by
  let M := constantSheaf R T
  let K := godementConstantNat R T
  let e := HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat M 0 (0 : ℤ) rfl
  let a := HomologicalComplex.extendMap (NativeGodement.resolutionAugmentation R T M)
    ComplexShape.embeddingUpNat
  let v : constantComplex R T ⟶ extendNat K := e.inv ≫ a
  have hv : v.f 0 =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom ≫
        (NativeGodement.augmentation R T).app M ≫
          (K.extendXIso ComplexShape.embeddingUpNat
            (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)).inv := by
    simp only [v, e, a, HomologicalComplex.comp_f,
      HomologicalComplex.extendSingleIso_inv_f,
      HomologicalComplex.extendMap_f _ _
        (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl),
      NativeGodement.resolutionAugmentation_f_zero,
      Category.assoc, Iso.inv_hom_id_assoc] <;>
      simp [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
        CochainComplex.single₀, K, godementConstantNat, Category.assoc]
    let E := (HomologicalComplex.single (ModuleSheaf R T) (.up ℕ) 0).obj M
    let s := E.extendXIso ComplexShape.embeddingUpNat
      (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)
    let k := K.extendXIso ComplexShape.embeddingUpNat
      (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)
    change 𝟙 M ≫ s.inv ≫ s.hom ≫ (NativeGodement.augmentation R T).app M ≫ k.inv =
      (NativeGodement.augmentation R T).app M ≫ k.inv
    simp only [Category.id_comp, Iso.inv_hom_id_assoc]
  have he : godementConstantAugmentation R T = v :=
    ((Classical.choose_spec (exists_godementConstantAugmentation R T)).2 v hv).symm
  change QuasiIso (godementConstantAugmentation R T)
  rw [he]
  letI : QuasiIso (NativeGodement.resolutionAugmentation R T M) :=
    NativeGodement.resolutionAugmentation_quasiIso R T M
  letI : QuasiIso a := by dsimp [a]; infer_instance
  dsimp [v]
  infer_instance

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
