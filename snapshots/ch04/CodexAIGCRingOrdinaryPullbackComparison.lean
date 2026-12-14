import CodexAIGCRingIntegerGlobalUnitPullback
import CodexAIGCRingAcyclicDirectImageComputation
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-! Naturality of the selected raw/ordinary comparison for the existing
ordinaryContinuousPullback, proved using a common injective replacement.
Only the original metrizability and local-contractibility premises remain. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace

namespace CodexAIGC.MixedHodge.RingContinuousSingular
open NativeModuleSheaves PetersSteenbrink.Ch04
variable (R : Type) [CommRing R] {X Y : TopCat.{0}} (f : X ⟶ Y)
variable [MetrizableSpace X] [MetrizableSpace Y]
variable (hX : LocallyContractibleSpace X) (hY : LocallyContractibleSpace Y)

local instance (T : TopCat.{0}) : (nativeGlobalSections R T).PreservesZeroMorphisms := by
  dsimp only [nativeGlobalSections]
  letI : (Sheaf.Γ (Opens.grothendieckTopology T) (ModuleCat.{0} R)).Additive :=
    Functor.additive_of_preserves_binary_products _
  infer_instance

theorem ordinaryContinuousPullback_sections (k : ℤ) :
    ordinaryContinuousPullback R f k ≫ (ordinarySectionsComputationIso R X hX k).hom =
      (ordinarySectionsComputationIso R Y hY k).hom ≫ homologyMap (integerNativeSheafPullback R f) k := by
  let KX := nativeContinuousSingularSheafBoundedComplex R (M := X)
  let KY := nativeContinuousSingularSheafBoundedComplex R (M := Y)
  let aX := ordinaryAugmentation R (M := X)
  let aY := ordinaryAugmentation R (M := Y)
  letI : QuasiIso aX.hom := ordinaryAugmentation_quasiIso R hX
  letI : QuasiIso aY.hom := ordinaryAugmentation_quasiIso R hY
  have hs : aY.hom ≫ (continuousPullbackPlus R f).hom =
      Classical.choose (exists_constantDirectImageComplex R f) ≫
        directImageComplexMap R f aX.hom :=
    congrArg (fun z => z.hom) (continuousAugmentedPullback_square R f)
  have ht := CodexAIGC.RingAcyclicDirectImageComputation.ordinary_pullback R X Y f KX KY
    (nativeContinuousSingularSheafTerm_globalSectionsAcyclic R (M := X))
    (nativeContinuousSingularSheafTerm_globalSectionsAcyclic R (M := Y))
    aX aY (continuousPullbackPlus R f) hs k
  change ordinaryContinuousPullback R f k ≫ (ordinarySectionsComputationIso R X hX k).hom =
    (ordinarySectionsComputationIso R Y hY k).hom ≫
      homologyMap (((nativeGlobalSections R Y).mapHomologicalComplex (.up ℤ)).map
        (continuousPullbackPlus R f).hom) k ≫
          homologyMap (globalPushforwardComplexIso R f KX.obj).hom k at ht
  simpa only [integerNativeSheafPullback, homologyMap_comp, Category.assoc] using ht

/-- The selected comparison transports the actual continuous cochain map
exactly to the existing ordinary continuous pullback. -/
theorem rawCohomologyIsoOrdinary_pullback (k : ℤ) :
    (rawCohomologyIsoOrdinary R hY k).hom ≫ ordinaryContinuousPullback R f k =
      homologyMap (integerRawPullback R f) k ≫ (rawCohomologyIsoOrdinary R hX k).hom := by
  apply (cancel_mono (ordinarySectionsComputationIso R X hX k).hom).mp
  calc
    _ = (rawCohomologyIsoOrdinary R hY k).hom ≫
        ((ordinarySectionsComputationIso R Y hY k).hom ≫
          homologyMap (integerNativeSheafPullback R f) k) := by
      rw [Category.assoc, ordinaryContinuousPullback_sections R f hX hY]
    _ = homologyMap (integerNativeGlobalUnit R Y) k ≫
        homologyMap (integerNativeSheafPullback R f) k := by
      rw [← Category.assoc, rawCohomologyIsoOrdinary_native_unit]
    _ = homologyMap (integerRawPullback R f) k ≫
        homologyMap (integerNativeGlobalUnit R X) k := by
      rw [← homologyMap_comp, ← integerNativeGlobalUnit_pullback, homologyMap_comp]
    _ = _ := by rw [Category.assoc, rawCohomologyIsoOrdinary_native_unit]

/-- The same normalization on the actual natural-degree raw carrier. -/
theorem continuousCohomologyIsoOrdinary_pullback (n : ℕ) :
    (continuousCohomologyIsoOrdinary R hY n).hom ≫
        ordinaryContinuousPullback R f (n : ℤ) =
      homologyMap (continuousRawPullback R f) n ≫
        (continuousCohomologyIsoOrdinary R hX n).hom := by
  let e := ComplexShape.embeddingUpNat
  let eX := (coefficientContinuousCochainComplex R (M := X)).extendHomologyIso e
    (show e.f n = (n : ℤ) from rfl)
  let eY := (coefficientContinuousCochainComplex R (M := Y)).extendHomologyIso e
    (show e.f n = (n : ℤ) from rfl)
  have hn := HomologicalComplex.extendHomologyIso_hom_naturality
    (continuousRawPullback R f) e (show e.f n = (n : ℤ) from rfl)
  have he : eY.inv ≫ homologyMap (integerRawPullback R f) (n : ℤ) =
      homologyMap (continuousRawPullback R f) n ≫ eX.inv := by
    apply (cancel_mono eX.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change eY.inv ≫ (homologyMap (extendMap (continuousRawPullback R f) e) (n : ℤ) ≫ eX.hom) = _
    rw [hn]
    exact eY.inv_hom_id_assoc _
  change (eY.inv ≫ (rawCohomologyIsoOrdinary R hY (n : ℤ)).hom) ≫
      ordinaryContinuousPullback R f (n : ℤ) =
    homologyMap (continuousRawPullback R f) n ≫
      (eX.inv ≫ (rawCohomologyIsoOrdinary R hX (n : ℤ)).hom)
  rw [Category.assoc, rawCohomologyIsoOrdinary_pullback R f hX hY,
    ← Category.assoc, he, Category.assoc]

include hX hY in
/-- Genuine topological homotopy gives equality of the existing ordinary
pullbacks through the selected comparison in every integer degree. -/
theorem ordinaryContinuousPullback_homotopy {g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (k : ℤ) :
    ordinaryContinuousPullback R f k = ordinaryContinuousPullback R g k := by
  have hh : homologyMap (integerRawPullback R f) k =
      homologyMap (integerRawPullback R g) k :=
    ((ContinuousSingular.continuousCochainHomotopy R H).extend
      ComplexShape.embeddingUpNat).homologyMap_eq k
  apply (cancel_epi (rawCohomologyIsoOrdinary R hY k).hom).mp
  rw [rawCohomologyIsoOrdinary_pullback R f hX hY,
    rawCohomologyIsoOrdinary_pullback R g hX hY, hh]

end CodexAIGC.MixedHodge.RingContinuousSingular

#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.ordinaryContinuousPullback_sections
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.rawCohomologyIsoOrdinary_pullback

#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousCohomologyIsoOrdinary_pullback
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.ordinaryContinuousPullback_homotopy
