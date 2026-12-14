import CodexAIGCRingContinuousGlobalUnitNaturality
import CodexAIGCRingContinuousAugmentedPullback

/-! The actual integer sections/pushforward square for the selected global
unit, retaining the original zero-extension and sections isomorphisms. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace

namespace CodexAIGC.MixedHodge.RingContinuousSingular
open NativeModuleSheaves NativeSheafCoefficients ContinuousSingular PetersSteenbrink.Ch04
variable (R : Type) [CommRing R] {X Y : TopCat.{0}} (f : X ⟶ Y)

local instance (T : TopCat.{0}) : (nativeGlobalSections R T).PreservesZeroMorphisms := by
  dsimp only [nativeGlobalSections]
  letI : (Sheaf.Γ (Opens.grothendieckTopology T) (ModuleCat.{0} R)).Additive :=
    Functor.additive_of_preserves_binary_products _
  infer_instance

private abbrev e := ComplexShape.embeddingUpNat
private abbrev LC (T : TopCat.{0}) := continuousCochainSheafComplex R T
private abbrev K (T : TopCat.{0}) := nativeContinuousSingularSheafBoundedComplex R (M := T)
private abbrev G (T : TopCat.{0}) := (nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)

def integerRawPullback : integerContinuousCochains R (M := Y) ⟶
    integerContinuousCochains R (M := X) := extendMap (continuousRawPullback R f) e

def integerNativeGlobalUnit (T : TopCat.{0}) :
    integerContinuousCochains R (M := T) ⟶ (G R T).obj (K R T).obj :=
  CodexAIGC.RingExtendToFunctorMap.map (nativeGlobalSections R T) (LC R T) e
    (nativeContinuousSingularGlobalSheafificationUnit R (M := T))

def integerNativeSheafPullback : (G R Y).obj (K R Y).obj ⟶ (G R X).obj (K R X).obj :=
  (G R Y).map (continuousPullbackPlus R f).hom ≫
    (globalPushforwardComplexIso R f (K R X).obj).hom

theorem nativePointPushforward_naturality {A B : ModuleSheaf R X} (u : A ⟶ B) :
    (nativeGlobalSections R Y).map ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).map u) ≫
        (globalPushforwardIso R f B).hom =
      (globalPushforwardIso R f A).hom ≫ (nativeGlobalSections R X).map u := by
  have hY := (globalSectionsWholeIso Y R).hom.naturality
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).map u)
  have hX : (wholeSections Y R).map ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).map u) ≫
      (globalSectionsWholeIso X R).inv.app B =
    (globalSectionsWholeIso X R).inv.app A ≫ (nativeGlobalSections R X).map u :=
    (globalSectionsWholeIso X R).inv.naturality u
  change (nativeGlobalSections R Y).map ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).map u) ≫
      ((globalSectionsWholeIso Y R).hom.app _ ≫ (globalSectionsWholeIso X R).inv.app _) =
    ((globalSectionsWholeIso Y R).hom.app _ ≫ (globalSectionsWholeIso X R).inv.app _) ≫
      (nativeGlobalSections R X).map u
  rw [← Category.assoc, hY, Category.assoc]
  simpa only [Category.assoc] using congrArg
    (fun z => (globalSectionsWholeIso Y R).hom.app
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).obj A) ≫ z) hX

theorem integerNativeGlobalUnit_comparison (T : TopCat.{0}) :
    integerNativeGlobalUnit R T ≫
        (nativeFunctorMapComplexExtendIso (nativeGlobalSections R T) (LC R T) e).hom =
      extendedGlobalUnit R (M := T) := by
  simp only [integerNativeGlobalUnit, CodexAIGC.RingExtendToFunctorMap.map,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- The full integer cochain square for actual native sections. -/
theorem integerNativeGlobalUnit_pullback :
    integerRawPullback R f ≫ integerNativeGlobalUnit R X =
      integerNativeGlobalUnit R Y ≫ integerNativeSheafPullback R f := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : ∃ n : ℕ, (n : ℤ) = i
  · obtain ⟨n, rfl⟩ := hi
    have hn := congrArg (fun z => z.f n) (actualNativeGlobalSheafificationUnit_pullback R f)
    change (continuousRawPullback R f).f n ≫
        (nativeContinuousSingularGlobalSheafificationUnit R (M := X)).f n =
      (nativeContinuousSingularGlobalSheafificationUnit R (M := Y)).f n ≫
        ((nativeGlobalSections R Y).map (continuousPullbackSheafDegree R f n) ≫
          (globalPushforwardIso R f ((LC R X).X n)).hom) at hn
    have hdegree : e.f n = (n : ℤ) := rfl
    simp only [HomologicalComplex.comp_f, integerRawPullback]
    rw [HomologicalComplex.extendMap_f (continuousRawPullback R f) e hdegree]
    rw [show (integerNativeGlobalUnit R X).f (n : ℤ) =
      ((coefficientContinuousCochainComplex R (M := X)).extendXIso e hdegree).hom ≫
        (nativeContinuousSingularGlobalSheafificationUnit R (M := X)).f n ≫
          (nativeGlobalSections R X).map ((LC R X).extendXIso e hdegree).inv from
      CodexAIGC.RingExtendToFunctorMap.map_f _ _ _ _ n]
    rw [show (integerNativeGlobalUnit R Y).f (n : ℤ) =
      ((coefficientContinuousCochainComplex R (M := Y)).extendXIso e hdegree).hom ≫
        (nativeContinuousSingularGlobalSheafificationUnit R (M := Y)).f n ≫
          (nativeGlobalSections R Y).map ((LC R Y).extendXIso e hdegree).inv from
      CodexAIGC.RingExtendToFunctorMap.map_f _ _ _ _ n]
    change
      (((coefficientContinuousCochainComplex R (M := Y)).extendXIso e hdegree).hom ≫
        (continuousRawPullback R f).f n ≫
          ((coefficientContinuousCochainComplex R (M := X)).extendXIso e hdegree).inv) ≫
        (((coefficientContinuousCochainComplex R (M := X)).extendXIso e hdegree).hom ≫
          (nativeContinuousSingularGlobalSheafificationUnit R (M := X)).f n ≫
            (nativeGlobalSections R X).map ((LC R X).extendXIso e hdegree).inv) =
      (((coefficientContinuousCochainComplex R (M := Y)).extendXIso e hdegree).hom ≫
        (nativeContinuousSingularGlobalSheafificationUnit R (M := Y)).f n ≫
          (nativeGlobalSections R Y).map ((LC R Y).extendXIso e hdegree).inv) ≫
        ((nativeGlobalSections R Y).map ((continuousPullbackPlus R f).hom.f (n : ℤ)) ≫
          (globalPushforwardIso R f ((K R X).obj.X (n : ℤ))).hom)
    rw [continuousPullbackPlus_f]
    simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
    have hc : (nativeGlobalSections R Y).map ((LC R Y).extendXIso e hdegree).inv ≫
        (nativeGlobalSections R Y).map ((LC R Y).extendXIso e hdegree).hom = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    rw [reassoc_of% hc]
    let q := ((coefficientContinuousCochainComplex R (M := Y)).extendXIso e hdegree).hom
    let ey := (nativeContinuousSingularGlobalSheafificationUnit R (M := Y)).f n
    let p := (nativeGlobalSections R Y).map (continuousPullbackSheafDegree R f n)
    let u := ((LC R X).extendXIso e hdegree).inv
    let g := (globalPushforwardIso R f ((LC R X).X n)).hom
    let uΓ := (nativeGlobalSections R X).map u
    have tail : (nativeGlobalSections R Y).map
          ((TopCat.Sheaf.pushforward (ModuleCat R) f).map u) ≫
        (globalPushforwardIso R f ((K R X).obj.X (n : ℤ))).hom = g ≫ uΓ :=
      nativePointPushforward_naturality R f u
    calc
      _ = q ≫ ey ≫ p ≫ g ≫ uΓ := by
        simpa only [Category.assoc] using congrArg (fun z => q ≫ z ≫ uΓ) hn
      _ = _ := congrArg (fun z => q ≫ ey ≫ p ≫ z) tail.symm
  · exact ((coefficientContinuousCochainComplex R (M := Y)).isZero_extend_X e i
      (by intro n hn; exact hi ⟨n, hn⟩)).eq_of_src _ _

variable [MetrizableSpace X] [MetrizableSpace Y]

def ordinarySectionsComputationIso (T : TopCat.{0}) [MetrizableSpace T]
    (hLC : LocallyContractibleSpace T) (k : ℤ) :
    ordinaryCohomology R T k ≅ ((G R T).obj (K R T).obj).homology k :=
  (nativeHypercohomologyFunctor R T k).mapIso (ordinaryDerivedIso R hLC) ≪≫
    nativeAcyclicHypercohomologyComputedIso R T (K R T)
      (nativeContinuousSingularSheafTerm_globalSectionsAcyclic R (M := T)) k

theorem ordinaryComputation_factor (T : TopCat.{0}) [MetrizableSpace T]
    (hLC : LocallyContractibleSpace T) (k : ℤ) :
    (ordinaryComputationIso R hLC k).hom = (ordinarySectionsComputationIso R T hLC k).hom ≫
      homologyMap (nativeFunctorMapComplexExtendIso (nativeGlobalSections R T) (LC R T) e).hom k := by
  rfl

theorem rawCohomologyIsoOrdinary_native_unit (T : TopCat.{0}) [MetrizableSpace T]
    (hLC : LocallyContractibleSpace T) (k : ℤ) :
    (rawCohomologyIsoOrdinary R hLC k).hom ≫ (ordinarySectionsComputationIso R T hLC k).hom =
      homologyMap (integerNativeGlobalUnit R T) k := by
  apply (cancel_mono (homologyMap
    (nativeFunctorMapComplexExtendIso (nativeGlobalSections R T) (LC R T) e).hom k)).mp
  calc
    _ = (rawCohomologyIsoOrdinary R hLC k).hom ≫ (ordinaryComputationIso R hLC k).hom := by
      rw [ordinaryComputation_factor, Category.assoc]
    _ = homologyMap (extendedGlobalUnit R (M := T)) k :=
      rawCohomologyIsoOrdinary_unit_normalization R hLC k
    _ = _ := by rw [← homologyMap_comp, integerNativeGlobalUnit_comparison]

end CodexAIGC.MixedHodge.RingContinuousSingular

#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.nativePointPushforward_naturality
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.integerNativeGlobalUnit_comparison
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.integerNativeGlobalUnit_pullback
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.ordinarySectionsComputationIso
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.rawCohomologyIsoOrdinary_native_unit
