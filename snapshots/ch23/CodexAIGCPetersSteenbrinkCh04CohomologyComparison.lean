import CodexAIGCPetersSteenbrinkCh04DerivedDirectImageGlobal
import CodexAIGCPetersSteenbrinkCh04Sec03Foundations
import CodexAIGCNativeAcyclicHypercohomologyComputation
import CodexAIGCNativeGlobalSectionsScalarComparison
import CodexAIGCNativeGodementObjectComputation
import CodexAIGCNativeGodementAugmentationNaturality
import CodexAIGCGodementPushAcyclic

/-! Canonical derived-global-sections comparison for j_* Godement constants.
All maps are built from actual augmentations and the whole-section adjunction
isomorphism, so later MHSs are not transported through arbitrary vector isomorphisms. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafCoefficients

theorem godementConstantTerm_acyclic (R : Type) [CommRing R] (T : TopCat) (n : ℤ) :
    NativeGlobalSectionsAcyclic R T ((godementConstantPlus R T).obj.X n) := by
  exact nativeGodementObjectTerm_acyclic R T (constantSheaf R T) n

theorem godementOpenDirectImageTerm_acyclic (R : Type) [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (n : ℤ) :
    NativeGlobalSectionsAcyclic R X.space ((godementDirectImagePlus R D).obj.X n) := by
  exact CodexAIGC.GodementPushAcyclic.objectTerm_acyclic R D.inclusion
    (constantSheaf R (TopCat.of D.openComplement)) n

def ordinaryToGodementHyperIso (R : Type) [CommRing R] (T : TopCat) (k : ℤ) :
    ordinaryCohomology R T k ≅ hypercohomology R T (godementConstantPlus R T) k := by
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf R T)
  let a := constantsToGodementPlus R T
  letI : IsIso (W.Q.map a) :=
    Localization.inverts W.Q W a (constantsToGodement_quasiIso R T)
  exact (nativeHypercohomologyFunctor R T k).mapIso (asIso (W.Q.map a))

/-- Canonical identification used throughout IV.3--IV.5. -/
def godementOpenCohomologyIso (R : Type) [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (k : ℤ) :
    hypercohomology R X.space (godementDirectImagePlus R D) k ≅
      ordinaryCohomology R (TopCat.of D.openComplement) k :=
  nativeAcyclicHypercohomologyComputedIso R X.space (godementDirectImagePlus R D)
    (godementOpenDirectImageTerm_acyclic R D) k ≪≫
  (homologyFunctor (ModuleCat R) (.up ℤ) k).mapIso
    (globalPushforwardComplexIso R D.inclusion
      (godementConstantPlus R (TopCat.of D.openComplement)).obj) ≪≫
  (nativeAcyclicHypercohomologyComputedIso R (TopCat.of D.openComplement)
    (godementConstantPlus R (TopCat.of D.openComplement))
      (godementConstantTerm_acyclic R (TopCat.of D.openComplement)) k).symm ≪≫
  (ordinaryToGodementHyperIso R (TopCat.of D.openComplement) k).symm

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
