import CodexAIGCPetersSteenbrinkCh04Sec01LocalStatements
import CodexAIGCFieldGodementInjective
import CodexAIGCDirectImageCochainFunctor
import CodexAIGCPetersSteenbrinkCh04Sec03ComparisonCore
import CodexAIGCOpenHolomorphicResolution

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients Comparison
open ExactFunctorFiltrations

theorem openConstantAugmentation_quasiIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : QuasiIso (openConstantAugmentation D) :=
  CodexAIGC.OpenHolomorphicResolution.quasiIso D

def openInjectiveAugmentation {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    (openHolomorphicDeRhamPlus D).obj ⟶
      nativePlusInjectiveComplex ℂ (TopCat.of D.openComplement) (openHolomorphicDeRhamPlus D) := by
  let C := openHolomorphicDeRhamPlus D
  letI : C.obj.IsStrictlyGE (nativePlusLowerBound ℂ (TopCat.of D.openComplement) C) := by
    exact Classical.choose_spec C.property
  exact nativeComplexInjectiveReplacementι ℂ (TopCat.of D.openComplement) C.obj
    (nativePlusLowerBound ℂ (TopCat.of D.openComplement) C)

/-- A genuine comparison lift into a K-injective replacement, constrained by
the actual constant augmentation. Different lifts are homotopic. -/
theorem exists_openGodementLift {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    ∃ g : extendNat (godementConstantNat ℂ (TopCat.of D.openComplement)) ⟶
      nativePlusInjectiveComplex ℂ (TopCat.of D.openComplement) (openHolomorphicDeRhamPlus D),
      godementConstantAugmentation ℂ (TopCat.of D.openComplement) ≫ g =
        openConstantAugmentation D ≫ openInjectiveAugmentation D :=
  by
    exact CodexAIGC.GodementComparisonLift.exists_lift ℂ (TopCat.of D.openComplement)
      (openHolomorphicDeRhamPlus D)
      (openConstantAugmentation D ≫ openInjectiveAugmentation D)

def openGodementLift {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :=
  Classical.choose (exists_openGodementLift D)

theorem openGodementLift_unique_up_to_homotopy {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X)
    (g h : extendNat (godementConstantNat ℂ (TopCat.of D.openComplement)) ⟶
      nativePlusInjectiveComplex ℂ (TopCat.of D.openComplement) (openHolomorphicDeRhamPlus D))
    (hg : godementConstantAugmentation ℂ (TopCat.of D.openComplement) ≫ g =
      openConstantAugmentation D ≫ openInjectiveAugmentation D)
    (hh : godementConstantAugmentation ℂ (TopCat.of D.openComplement) ≫ h =
      openConstantAugmentation D ≫ openInjectiveAugmentation D) :
    Nonempty (Homotopy g h) := by
  letI : HasDerivedCategory (ModuleSheaf ℂ (TopCat.of D.openComplement)) :=
    HasDerivedCategory.standard _
  letI : QuasiIso (godementConstantAugmentation ℂ (TopCat.of D.openComplement)) :=
    constantsToGodement_quasiIso ℂ (TopCat.of D.openComplement)
  letI : (openHolomorphicDeRhamPlus D).obj.IsStrictlyGE
      (nativePlusLowerBound ℂ (TopCat.of D.openComplement) (openHolomorphicDeRhamPlus D)) :=
    nativePlusLowerBound_isStrictlyGE ℂ (TopCat.of D.openComplement) (openHolomorphicDeRhamPlus D)
  letI : (nativePlusInjectiveComplex ℂ (TopCat.of D.openComplement)
      (openHolomorphicDeRhamPlus D)).IsKInjective :=
    nativeComplexInjectiveReplacement_isKInjective ℂ (TopCat.of D.openComplement)
      (openHolomorphicDeRhamPlus D).obj
        (nativePlusLowerBound ℂ (TopCat.of D.openComplement) (openHolomorphicDeRhamPlus D))
  exact KInjectiveLift.homotopy_unique (godementConstantAugmentation ℂ (TopCat.of D.openComplement))
    g h (Homotopy.ofEq (hg.trans hh.symm))


theorem derivedOpenDeRham_bounded {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    ∃ n : ℤ, (derivedDirectImageComplex ℂ D.inclusion (openHolomorphicDeRhamPlus D)).IsStrictlyGE n :=
  by exact derivedDirectImage_bounded ℂ D.inclusion (openHolomorphicDeRhamPlus D)

def derivedOpenDeRhamPlus {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    CochainComplex.Plus (ModuleSheaf ℂ X.space) :=
  ⟨derivedDirectImageComplex ℂ D.inclusion (openHolomorphicDeRhamPlus D),
    derivedOpenDeRham_bounded D⟩

def godementToDerivedOpen {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    godementDirectImagePlus ℂ D ⟶ derivedOpenDeRhamPlus D :=
  ⟨directImageComplexMap ℂ D.inclusion (openGodementLift D)⟩

def puncturedAdjunctionUnit {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    (puncturedPlus D).obj ⟶
      directImageComplex ℂ D.inclusion (openHolomorphicDeRhamPlus D).obj :=
  CochainComplex.ofHom (fun n =>
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℂ) D.inclusion).unit.app
      ((puncturedPlus D).obj.X n)) (by
        intro n
        simpa only [directImageComplex, inverseImageComplex, openHolomorphicDeRhamPlus,
          inverseImagePlus, CochainComplex.of_d, Functor.comp_map, Functor.id_map] using
          ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℂ) D.inclusion).unit.naturality
            ((puncturedPlus D).obj.d n (n+1))).symm)

def puncturedToDerivedOpen {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    puncturedPlus D ⟶ derivedOpenDeRhamPlus D :=
  ⟨puncturedAdjunctionUnit D ≫ directImageToDerived ℂ D.inclusion (openHolomorphicDeRhamPlus D)⟩

def logToPunctured {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    logarithmicPlus D ⟶ puncturedPlus D := ⟨logInclusion D⟩

theorem godementToDerivedOpen_quasiIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : QuasiIso (godementToDerivedOpen D).hom := by
  let S := TopCat.of D.openComplement
  let C := openHolomorphicDeRhamPlus D
  let d := nativePlusLowerBound ℂ S C
  letI : C.obj.IsStrictlyGE d := nativePlusLowerBound_isStrictlyGE ℂ S C
  letI : (extendNat (godementConstantNat ℂ S)).IsKInjective :=
    CodexAIGC.FieldGodementInjective.isKInjective ℂ S (constantSheaf ℂ S)
  letI : (nativePlusInjectiveComplex ℂ S C).IsKInjective :=
    nativeComplexInjectiveReplacement_isKInjective ℂ S C.obj d
  letI : QuasiIso (godementConstantAugmentation ℂ S) := constantsToGodement_quasiIso ℂ S
  letI : QuasiIso (openConstantAugmentation D) := openConstantAugmentation_quasiIso D
  letI : QuasiIso (openInjectiveAugmentation D) :=
    nativeComplexInjectiveReplacementι_quasiIso ℂ S C.obj d
  letI : QuasiIso (godementConstantAugmentation ℂ S ≫ openGodementLift D) := by
    have h : godementConstantAugmentation ℂ S ≫ openGodementLift D =
        openConstantAugmentation D ≫ openInjectiveAugmentation D :=
      Classical.choose_spec (exists_openGodementLift D)
    rw [h]
    infer_instance
  letI : QuasiIso (openGodementLift D) :=
    quasiIso_of_comp_left (godementConstantAugmentation ℂ S) (openGodementLift D)
  exact CodexAIGC.DirectImageCochainFunctor.map_quasiIso ℂ D.inclusion (openGodementLift D)

theorem puncturedToDerivedOpen_quasiIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : QuasiIso (puncturedToDerivedOpen D).hom := by
  letI (n : ℤ) : IsIso ((puncturedAdjunctionUnit D).f n) :=
    puncturedPlus_unit_component_isIso D n
  letI : IsIso (puncturedAdjunctionUnit D) := HomologicalComplex.Hom.isIso_of_components _
  letI : QuasiIso (directImageToDerived ℂ D.inclusion (openHolomorphicDeRhamPlus D)) :=
    proposition_4_3_natural_directImage D
  change QuasiIso (puncturedAdjunctionUnit D ≫ directImageToDerived ℂ D.inclusion
    (openHolomorphicDeRhamPlus D))
  infer_instance

theorem exists_restrictWeightedMap {R S : Type} [CommRing R] [CommRing S]
    {T : TopCat} (f : R →+* S) {C E : BoundedFiltered S T} (g : WeightedMap C E) :
    ∃! u : WeightedMap (C.restrictCoefficients f) (E.restrictCoefficients f),
      u.chainMap = (restrictComplex T f).map g.chainMap := by
  letI : (restrictComplex T f).PreservesMonomorphisms := by
    dsimp [restrictComplex]
    infer_instance
  let u : WeightedMap (C.restrictCoefficients f) (E.restrictCoefficients f) :=
    { chainMap := (restrictComplex T f).map g.chainMap
      weightMap m := (mappedSubobjectIso (restrictComplex T f) (C.weight.step m)).hom ≫
        (restrictComplex T f).map (g.weightMap m) ≫
        (mappedSubobjectIso (restrictComplex T f) (E.weight.step m)).inv
      comm m := by
        dsimp only [BoundedFiltered.restrictCoefficients, Increasing.restrictCoefficients]
        simp only [Category.assoc, mappedSubobjectIso_inv_arrow]
        rw [← Functor.map_comp, g.comm, Functor.map_comp,
          ← Category.assoc, mappedSubobjectIso_hom_arrow] }
  refine ⟨u, rfl, ?_⟩
  intro v hv
  apply WeightedMap.ext
  exact hv

def restrictWeightedFunctor {R S : Type} [CommRing R] [CommRing S]
    {T : TopCat} (f : R →+* S) : BoundedFiltered S T ⥤ BoundedFiltered R T where
  obj C := C.restrictCoefficients f
  map g := Classical.choose (exists_restrictWeightedMap f g)
  map_id := by
    intro C
    apply WeightedMap.ext
    change (Classical.choose (exists_restrictWeightedMap f (𝟙 C))).chainMap = 𝟙 _
    rw [(Classical.choose_spec (exists_restrictWeightedMap f (𝟙 C))).1]
    exact (restrictComplex T f).map_id _
  map_comp := by
    intro C E G g h
    apply WeightedMap.ext
    change (Classical.choose (exists_restrictWeightedMap f (g ≫ h))).chainMap =
      (Classical.choose (exists_restrictWeightedMap f g)).chainMap ≫
        (Classical.choose (exists_restrictWeightedMap f h)).chainMap
    rw [(Classical.choose_spec (exists_restrictWeightedMap f (g ≫ h))).1,
      (Classical.choose_spec (exists_restrictWeightedMap f g)).1,
      (Classical.choose_spec (exists_restrictWeightedMap f h)).1]
    exact (restrictComplex T f).map_comp _ _

theorem restrictWeightedFunctor_quasiIso {R S : Type} [CommRing R] [CommRing S]
    {T : TopCat} (f : R →+* S) {C E : BoundedFiltered S T} (g : C ⟶ E)
    (hg : FilteredQuasiIso S T g) :
    FilteredQuasiIso R T ((restrictWeightedFunctor f).map g) := by
  let F := restrictComplex T f
  letI : F.Additive := by dsimp [F, restrictComplex]; infer_instance
  letI : F.PreservesMonomorphisms := by dsimp [F, restrictComplex]; infer_instance
  letI : F.PreservesHomology := by dsimp [F, restrictComplex]; infer_instance
  let u : WeightedMap (C.restrictCoefficients f) (E.restrictCoefficients f) :=
    (restrictWeightedFunctor f).map g
  have hu : u.chainMap = F.map g.chainMap :=
    (Classical.choose_spec (exists_restrictWeightedMap f g)).1
  have hw (a : ℤ) : u.weightMap a ≫ (mappedSubobjectIso F (E.weight.step a)).hom =
      (mappedSubobjectIso F (C.weight.step a)).hom ≫ F.map (g.weightMap a) := by
    apply (cancel_mono (F.map (E.weight.step a).arrow)).1
    simp only [Category.assoc, mappedSubobjectIso_hom_arrow]
    rw [← Functor.map_comp, g.comm, Functor.map_comp,
      ← Category.assoc, mappedSubobjectIso_hom_arrow]
    exact (u.comm a).trans (congrArg
      (fun v => ((C.restrictCoefficients f).weight.step a).arrow ≫ v) hu)
  intro m
  let eC := C.restrictCoefficientsGradedIso f m
  let eE := E.restrictCoefficientsGradedIso f m
  have hC : cokernel.π ((C.restrictCoefficients f).weight.gradedInclusion m) ≫ eC.hom =
      (mappedSubobjectIso F (C.weight.step m)).hom ≫ F.map (cokernel.π (C.weight.gradedInclusion m)) :=
    mappedSubquotientIso_projection F (C.weight.step (m-1)) (C.weight.step m) _
  have hE : cokernel.π ((E.restrictCoefficients f).weight.gradedInclusion m) ≫ eE.hom =
      (mappedSubobjectIso F (E.weight.step m)).hom ≫ F.map (cokernel.π (E.weight.gradedInclusion m)) :=
    mappedSubquotientIso_projection F (E.weight.step (m-1)) (E.weight.step m) _
  have hs : eC.hom ≫ F.map (g.gradedMap m) = u.gradedMap m ≫ eE.hom := by
    apply (cancel_epi (cokernel.π ((C.restrictCoefficients f).weight.gradedInclusion m))).1
    rw [← Category.assoc, hC, Category.assoc, ← Functor.map_comp]
    simp only [WeightedMap.gradedMap, cokernel.map, cokernel.π_desc]
    rw [Functor.map_comp, ← Category.assoc, ← hw m]
    rw [Category.assoc, ← hE]
    simp only [cokernel.π_desc_assoc, Category.assoc]
  letI : QuasiIso (g.gradedMap m) := hg m
  haveI : QuasiIso (F.map (g.gradedMap m)) := by dsimp [F, restrictComplex]; infer_instance
  exact quasiIso_of_arrow_mk_iso (F.map (g.gradedMap m))
    (u.gradedMap m) (Arrow.isoMk' _ _ eC eE hs).symm

theorem exists_canonicalCoefficientWeighted {R S : Type} [CommRing R] [CommRing S]
    {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (f : R →+* S) :
    ∃! u : WeightedMap (canonicalFiltered (godementDirectImagePlus R D))
      ((canonicalFiltered (godementDirectImagePlus S D)).restrictCoefficients f),
      u.chainMap = godementCoefficient D f := by
  exact CanonicalCoefficientFiltration.exists_map (godementDirectImagePlus R D)
    (godementDirectImagePlus S D) f (godementCoefficient D f)


def canonicalCoefficientWeighted {R S : Type} [CommRing R] [CommRing S]
    {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (f : R →+* S) :=
  Classical.choose (exists_canonicalCoefficientWeighted D f)

/-- The complete actual zigzag displayed in Proposition 4.11.
Only the first coefficient arrow is arbitrary for the pseudo-morphism relation;
it is nevertheless fixed by the genuine constant coefficient map. -/
def hodgeDeRhamBeta {R : Type} [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (f : R →+* ℂ) :
    SourceLinearWeightedSheafComparison f
      (canonicalFiltered (godementDirectImagePlus R D)) (logBifiltered D).weightFrontend where
  intermediate := (canonicalFiltered (godementDirectImagePlus ℂ D)).restrictCoefficients f
  first := canonicalCoefficientWeighted D f
  shape := .forward (.backward (.backward (.forward .nil)))
  tail := .forward
    ((restrictWeightedFunctor f).map (canonicalFilteredMap (godementToDerivedOpen D)))
    (restrictWeightedFunctor_quasiIso f _
      (canonicalFilteredMap_quasiIso _ (godementToDerivedOpen_quasiIso D)))
    (.backward
      ((restrictWeightedFunctor f).map (canonicalFilteredMap (puncturedToDerivedOpen D)))
      (restrictWeightedFunctor_quasiIso f _
        (canonicalFilteredMap_quasiIso _ (puncturedToDerivedOpen_quasiIso D)))
      (.backward
        ((restrictWeightedFunctor f).map (canonicalFilteredMap (logToPunctured D)))
        (restrictWeightedFunctor_quasiIso f _
          (canonicalFilteredMap_quasiIso _ (proposition_4_3_inclusion D)))
        (.forward ((restrictWeightedFunctor f).map (tauToWeight D))
          (restrictWeightedFunctor_quasiIso f _ (lemma_4_9_1 D)) (.nil _))))

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.puncturedToDerivedOpen_quasiIso
