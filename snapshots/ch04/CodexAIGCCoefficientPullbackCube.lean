import CodexAIGCCoefficientInjectiveLift
import CodexAIGCConstantCoefficientPullbackSquare
import CodexAIGCContinuousInjectiveLift

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.CoefficientPullbackCube
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04
variable {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) (hσ : σ.Flat)
    {Y X : TopCat.{0}} (f : Y ⟶ X)

private def aug (K : Type) [CommRing K] (Z : TopCat.{0}) :=
  (NativeStrictReplacementComparison.augmentation K Z (constantPlus K Z)).hom

def constantMap (Z : TopCat.{0}) : constantPlus R Z ⟶ restrictPlus Z σ (constantPlus S Z) :=
  ObjectProperty.homMk (constantCoefficientComplex Z σ)

def coefficient (Z : TopCat.{0}) :=
  CoefficientInjectiveLift.lift Z σ hσ (constantPlus R Z) (constantPlus S Z) (constantMap σ Z)

private theorem coefficient_square (Z : TopCat.{0}) :
    aug R Z ≫ (coefficient σ hσ Z).hom =
      constantCoefficientComplex Z σ ≫ (restrictComplex Z σ).map (aug S Z) := by
  exact congrArg (fun m => m.hom)
    (CoefficientInjectiveLift.square Z σ hσ (constantPlus R Z) (constantPlus S Z) (constantMap σ Z))

private theorem continuous_square (K : Type) [CommRing K] {V U : TopCat.{0}} (g : V ⟶ U) :
    aug K U ≫ (ContinuousInjectiveLift.lift K g).hom =
      Classical.choose (exists_constantDirectImageComplex K g) ≫ directImageComplexMap K g (aug K V) := by
  exact congrArg (fun m => m.hom) (ContinuousInjectiveLift.square K g)

def left : nativePlusInjectiveComplex R X (constantPlus R X) ⟶
    directImageComplex R f ((restrictComplex Y σ).obj (nativePlusInjectiveComplex S Y (constantPlus S Y))) :=
  (ContinuousInjectiveLift.lift R f).hom ≫ directImageComplexMap R f (coefficient σ hσ Y).hom

def right : nativePlusInjectiveComplex R X (constantPlus R X) ⟶
    directImageComplex R f ((restrictComplex Y σ).obj (nativePlusInjectiveComplex S Y (constantPlus S Y))) :=
  (coefficient σ hσ X).hom ≫ (restrictComplex X σ).map (ContinuousInjectiveLift.lift S f).hom ≫
    (CoefficientDirectImage.complexIso σ f (nativePlusInjectiveComplex S Y (constantPlus S Y))).hom

theorem after_source : aug R X ≫ left σ hσ f = aug R X ≫ right σ hσ f := by
  let TX := restrictComplex X σ
  let TY := restrictComplex Y σ
  let wR := Classical.choose (exists_constantDirectImageComplex R f)
  let wS := Classical.choose (exists_constantDirectImageComplex S f)
  let pX := constantCoefficientComplex X σ
  let pY := constantCoefficientComplex Y σ
  let cX := (coefficient σ hσ X).hom
  let cY := (coefficient σ hσ Y).hom
  let jR := (ContinuousInjectiveLift.lift R f).hom
  let jS := (ContinuousInjectiveLift.lift S f).hom
  let e₀ := (CoefficientDirectImage.complexIso σ f (constantComplex S Y)).hom
  let eI := (CoefficientDirectImage.complexIso σ f (nativePlusInjectiveComplex S Y (constantPlus S Y))).hom
  have hcX : aug R X ≫ cX = pX ≫ TX.map (aug S X) := coefficient_square σ hσ X
  have hcY : aug R Y ≫ cY = pY ≫ TY.map (aug S Y) := coefficient_square σ hσ Y
  have hjR : aug R X ≫ jR = wR ≫ directImageComplexMap R f (aug R Y) := continuous_square R f
  have hjS : aug S X ≫ jS = wS ≫ directImageComplexMap S f (aug S Y) := continuous_square S f
  have hn := CoefficientDirectImage.map_naturality σ f (aug S Y)
  change TX.map (directImageComplexMap S f (aug S Y)) ≫ eI =
    e₀ ≫ directImageComplexMap R f (TY.map (aug S Y)) at hn
  change aug R X ≫ (jR ≫ directImageComplexMap R f cY) = aug R X ≫ (cX ≫ TX.map jS ≫ eI)
  calc
   _ = (wR ≫ directImageComplexMap R f (aug R Y)) ≫ directImageComplexMap R f cY := by
     rw [← Category.assoc,hjR]
   _ = wR ≫ directImageComplexMap R f (aug R Y ≫ cY) := by
     rw [Category.assoc,← DirectImageComposition.map_comp]
   _ = wR ≫ directImageComplexMap R f (pY ≫ TY.map (aug S Y)) :=
     congrArg (fun m => wR ≫ directImageComplexMap R f m) hcY
   _ = (wR ≫ directImageComplexMap R f pY) ≫ directImageComplexMap R f (TY.map (aug S Y)) := by
     rw [DirectImageComposition.map_comp,Category.assoc]
   _ = (pX ≫ TX.map wS ≫ e₀) ≫ directImageComplexMap R f (TY.map (aug S Y)) :=
     congrArg (fun m => m ≫ directImageComplexMap R f (TY.map (aug S Y)))
       (ConstantCoefficientPullbackSquare.complex σ f)
   _ = pX ≫ TX.map wS ≫ (TX.map (directImageComplexMap S f (aug S Y)) ≫ eI) := by
     simp only [Category.assoc]
     rw [← hn]
   _ = pX ≫ TX.map (wS ≫ directImageComplexMap S f (aug S Y)) ≫ eI := by
     simp only [CategoryTheory.Functor.map_comp,Category.assoc]
   _ = pX ≫ TX.map (aug S X ≫ jS) ≫ eI := congrArg (fun m => pX ≫ TX.map m ≫ eI) hjS.symm
   _ = (pX ≫ TX.map (aug S X)) ≫ TX.map jS ≫ eI := by
     simp only [CategoryTheory.Functor.map_comp,Category.assoc]
   _ = (aug R X ≫ cX) ≫ TX.map jS ≫ eI := congrArg (fun m => m ≫ TX.map jS ≫ eI) hcX.symm
   _ = _ := by simp only [Category.assoc]

theorem homotopy : Nonempty (Homotopy (left σ hσ f) (right σ hσ f)) := by
  let J := CoefficientInjectiveLift.restrictedChosen Y σ (constantPlus S Y)
  letI (i : ℤ) : Injective (J.obj.X i) := CoefficientInjectiveLift.restricted_degree Y σ hσ (constantPlus S Y) i
  letI : (directImageComplex R f J.obj).IsKInjective := DirectImageInjectives.complex_kInjective R f J
  letI : (directImageComplex R f ((restrictComplex Y σ).obj
      (nativePlusInjectiveComplex S Y (constantPlus S Y)))).IsKInjective := by
    change (directImageComplex R f J.obj).IsKInjective
    infer_instance
  letI : HasDerivedCategory (ModuleSheaf R X) := HasDerivedCategory.standard _
  letI : QuasiIso (aug R X) := by
    change QuasiIso (NativeStrictReplacementComparison.augmentation R X (constantPlus R X)).hom
    infer_instance
  exact KInjectiveLift.homotopy_unique (aug R X) (left σ hσ f) (right σ hσ f)
    (Homotopy.ofEq (after_source σ hσ f))

end CodexAIGC.CoefficientPullbackCube
