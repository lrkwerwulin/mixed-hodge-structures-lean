import CodexAIGCCoefficientPullbackSectionsCube

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.OrdinaryCoefficientPullbackNaturality
open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04
variable {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) (hσ : σ.Flat)
    {Y X : TopCat.{0}} (f : Y ⟶ X)
local instance : (ModuleCat.restrictScalars.{0,0,0} σ).PreservesHomology :=
  ((Functor.exact_tfae (ModuleCat.restrictScalars σ)).out 3 2).mp
    (show PreservesFiniteLimits (ModuleCat.restrictScalars σ) ∧
      PreservesFiniteColimits (ModuleCat.restrictScalars σ) from ⟨inferInstance,inferInstance⟩)

def adjoint (Z : TopCat.{0}) (n : ℤ) :=
  ((ModuleCat.extendRestrictScalarsAdj σ).homEquiv _ _)
    (ordinaryCoefficientComparison Z σ hσ n)

theorem coefficient_computed (Z : TopCat.{0}) (n : ℤ) :
    adjoint σ hσ Z n ≫
      (ModuleCat.restrictScalars σ).map (nativeHypercohomologyComputedIso S Z (constantPlus S Z) n).hom =
    (nativeHypercohomologyComputedIso R Z (constantPlus R Z) n).hom ≫
      homologyMap (CoefficientPullbackSectionsCube.changeMap σ hσ Z) n ≫
      (mappedCohomologyIso (ModuleCat.restrictScalars σ)
        (((nativeGlobalSections S Z).mapHomologicalComplex (.up ℤ)).obj
          (nativePlusInjectiveComplex S Z (constantPlus S Z))) n).hom := by
  have h := CoefficientComputationNormalization.normalized Z σ hσ
    (constantPlus R Z) (constantPlus S Z) (CoefficientPullbackCube.constantMap σ Z) n
  simpa only [adjoint,ordinaryCoefficientComparison,CoefficientPullbackSectionsCube.changeMap,
    homologyMap_comp,Category.assoc] using! h

theorem pull_computed (K : Type) [CommRing K] {V U : TopCat.{0}} (g : V ⟶ U) (n : ℤ) :
    ordinaryContinuousPullback K g n ≫
      (nativeHypercohomologyComputedIso K V (constantPlus K V) n).hom =
    (nativeHypercohomologyComputedIso K U (constantPlus K U) n).hom ≫
      homologyMap (CoefficientPullbackSectionsCube.pull K g) n := by
  rw [ContinuousInjectiveLift.formula]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,CoefficientPullbackSectionsCube.pull]

theorem adjoint_naturality (n : ℤ) :
    ordinaryContinuousPullback R f n ≫ adjoint σ hσ Y n =
      adjoint σ hσ X n ≫ (ModuleCat.restrictScalars σ).map (ordinaryContinuousPullback S f n) := by
  let U := ModuleCat.restrictScalars σ
  let PR := ordinaryContinuousPullback R f n
  let PS := ordinaryContinuousPullback S f n
  let aX := adjoint σ hσ X n
  let aY := adjoint σ hσ Y n
  let ERX := nativeHypercohomologyComputedIso R X (constantPlus R X) n
  let ERY := nativeHypercohomologyComputedIso R Y (constantPlus R Y) n
  let ESX := nativeHypercohomologyComputedIso S X (constantPlus S X) n
  let ESY := nativeHypercohomologyComputedIso S Y (constantPlus S Y) n
  let cX := homologyMap (CoefficientPullbackSectionsCube.changeMap σ hσ X) n
  let cY := homologyMap (CoefficientPullbackSectionsCube.changeMap σ hσ Y) n
  let pR := homologyMap (CoefficientPullbackSectionsCube.pull R f) n
  let pS := homologyMap (CoefficientPullbackSectionsCube.pull S f) n
  let φX := (mappedCohomologyIso U
    (((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj
      (nativePlusInjectiveComplex S X (constantPlus S X))) n).hom
  let φY := (mappedCohomologyIso U
    (((nativeGlobalSections S Y).mapHomologicalComplex (.up ℤ)).obj
      (nativePlusInjectiveComplex S Y (constantPlus S Y))) n).hom
  have hX : aX ≫ U.map ESX.hom = ERX.hom ≫ cX ≫ φX := coefficient_computed σ hσ X n
  have hY : aY ≫ U.map ESY.hom = ERY.hom ≫ cY ≫ φY := coefficient_computed σ hσ Y n
  have hR : PR ≫ ERY.hom = ERX.hom ≫ pR := pull_computed R f n
  have hS : U.map PS ≫ U.map ESY.hom = U.map ESX.hom ≫ U.map pS := by
    simpa only [CategoryTheory.Functor.map_comp] using congrArg (fun m => U.map m) (pull_computed S f n)
  have hc : pR ≫ cY ≫ φY = cX ≫ φX ≫ U.map pS :=
    CoefficientPullbackSectionsCube.mapped_homology_square σ hσ f n
  change PR ≫ aY = aX ≫ U.map PS
  apply (cancel_mono (U.map ESY.hom)).mp
  calc
    (PR ≫ aY) ≫ U.map ESY.hom = PR ≫ (aY ≫ U.map ESY.hom) := Category.assoc _ _ _
    _ = PR ≫ (ERY.hom ≫ cY ≫ φY) := congrArg (fun m => PR ≫ m) hY
    _ = (ERX.hom ≫ pR) ≫ cY ≫ φY := by rw [← Category.assoc PR,hR]
    _ = ERX.hom ≫ (cX ≫ φX ≫ U.map pS) := by simp only [Category.assoc]; rw [hc]
    _ = (aX ≫ U.map ESX.hom) ≫ U.map pS := by rw [hX]; simp only [Category.assoc]
    _ = aX ≫ (U.map PS ≫ U.map ESY.hom) := by rw [hS]; simp only [Category.assoc]
    _ = (aX ≫ U.map PS) ≫ U.map ESY.hom := (Category.assoc _ _ _).symm

theorem naturality (n : ℤ) :
    (ModuleCat.extendScalars σ).map (ordinaryContinuousPullback R f n) ≫
      ordinaryCoefficientComparison Y σ hσ n =
    ordinaryCoefficientComparison X σ hσ n ≫ ordinaryContinuousPullback S f n := by
  apply ((ModuleCat.extendRestrictScalarsAdj σ).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left,Adjunction.homEquiv_naturality_right]
  exact adjoint_naturality σ hσ f n

end CodexAIGC.OrdinaryCoefficientPullbackNaturality
