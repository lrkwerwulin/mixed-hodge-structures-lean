import CodexAIGCPetersSteenbrinkCh04TopologicalCohomology
import CodexAIGCDirectImageInjectives
import CodexAIGCNativeStrictReplacementNormalization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.ContinuousInjectiveLift
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04
variable (R : Type) [CommRing R] {Y X : TopCat.{0}} (f : Y ⟶ X)

theorem target_degree (i : ℤ) :
    Injective ((derivedDirectImagePlus R f (constantPlus R Y)).obj.X i) := by
  let D := constantPlus R Y
  letI : D.obj.IsStrictlyGE (nativePlusLowerBound R Y D) := nativePlusLowerBound_isStrictlyGE R Y D
  letI : Injective ((nativePlusInjectiveComplex R Y D).X i) :=
    nativeComplexInjectiveReplacement_degree_injective R Y D.obj (nativePlusLowerBound R Y D) i
  letI : (TopCat.Sheaf.pushforward (ModuleCat R) f).PreservesInjectiveObjects :=
    DirectImageInjectives.preserves R f
  change Injective ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj ((nativePlusInjectiveComplex R Y D).X i))
  infer_instance

theorem exists_lift :
    ∃ g : NativeStrictReplacementComparison.chosenPlus R X (constantPlus R X) ⟶
        derivedDirectImagePlus R f (constantPlus R Y),
      NativeStrictReplacementComparison.augmentation R X (constantPlus R X) ≫ g =
        constantToDerivedDirectImage R f := by
  letI (i : ℤ) : Injective ((derivedDirectImagePlus R f (constantPlus R Y)).obj.X i) := target_degree R f i
  exact StrictInjectiveLift.exists_lift
    (NativeStrictReplacementComparison.augmentation R X (constantPlus R X)) (constantToDerivedDirectImage R f)

def lift := Classical.choose (exists_lift R f)

theorem square :
    NativeStrictReplacementComparison.augmentation R X (constantPlus R X) ≫ lift R f =
      constantToDerivedDirectImage R f := Classical.choose_spec (exists_lift R f)

theorem formula (n : ℤ) :
    ordinaryContinuousPullback R f n =
      (nativeHypercohomologyComputedIso R X (constantPlus R X) n).hom ≫
        homologyMap ((((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map (lift R f).hom) ≫
          (globalPushforwardComplexIso R f (nativePlusInjectiveComplex R Y (constantPlus R Y))).hom) n ≫
        (nativeHypercohomologyComputedIso R Y (constantPlus R Y) n).inv := by
  have hs := congrArg (fun m => m.hom) (square R f)
  change injectiveAugmentation R X (constantPlus R X) ≫ (lift R f).hom =
    (constantToDerivedDirectImage R f).hom at hs
  exact DirectImageRepresentative.formula R X f (constantPlus R X) (constantPlus R Y)
    (constantToDerivedDirectImage R f) (lift R f).hom (Homotopy.ofEq hs.symm) n

end CodexAIGC.ContinuousInjectiveLift
