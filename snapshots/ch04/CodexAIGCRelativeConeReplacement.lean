import CodexAIGCRelativeConeNaturality
import CodexAIGCNativeHypercohomologyAnyReplacementNaturality
import CodexAIGCNativeReplacementComparisonIdentity
import CodexAIGCNativeHypercohomologySourceCone
import CodexAIGCPetersSteenbrinkCh04DerivedCohomology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.RelativeConeReplacement
open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
open MixedHodge.NativeSheafFilteredComplexData MixedHodge.NativeSheafCoefficients
variable (R : Type) [CommRing R] (X : TopCat)

def relative {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :=
  shiftPlus R X (nativeBoundedMappingCone R X f) (-1)

def toSource {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) : relative R X f ⟶ K :=
  ObjectProperty.homMk (RelativeConeProjection.projection f.hom)

def replacement {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :=
  (nativeReplacementCone R X f)⟦(-1 : ℤ)⟧

instance replacement_kInjective {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    (replacement R X f).IsKInjective := by
  dsimp only [replacement]
  infer_instance

def arrow {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    (relative R X f).obj ⟶ replacement R X f := by
  dsimp only [relative,shiftPlus,nativeBoundedMappingCone,replacement]
  exact (CategoryTheory.shiftFunctor (CochainComplex (ModuleSheaf R X) ℤ) (-1)).map
    (nativeReplacementConeArrow R X f)

instance arrow_quasiIso {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    QuasiIso (arrow R X f) := by
  change QuasiIso ((CategoryTheory.shiftFunctor (CochainComplex (ModuleSheaf R X) ℤ) (-1)).map
    (nativeReplacementConeArrow R X f))
  infer_instance

theorem square {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    (toSource R X f).hom ≫ nativeComplexInjectiveReplacementι R X K.obj (nativePlusLowerBound R X K) =
      arrow R X f ≫ RelativeConeProjection.projection (nativeReplacementChainMap R X f) := by
  exact (RelativeConeNaturality.projection_naturality (nativeReplacementChainMap_homotopy R X f)).symm

def iso {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) (n : ℤ) :=
  nativeHypercohomologyAnyReplacementIso R X (relative R X f) (replacement R X f) (arrow R X f) n

theorem self (K : CochainComplex.Plus (ModuleSheaf R X)) (n : ℤ) :
    nativeHypercohomologyAnyReplacementIso R X K (nativePlusInjectiveComplex R X K)
      (nativeComplexInjectiveReplacementι R X K.obj (nativePlusLowerBound R X K)) n =
      nativeHypercohomologyComputedIso R X K n := by
  dsimp only [nativeHypercohomologyAnyReplacementIso,nativeHypercohomologyComputedIso]
  rw [nativeAnyReplacementIso_self]
  rfl

theorem projection_square {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) (n : ℤ) :
    (hypercohomologyComparisonFunctor X R n).map (toSource R X f) ≫
      (nativeHypercohomologyComputedIso R X K n).hom =
    (iso R X f n).hom ≫ homologyMap
      (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
        (RelativeConeProjection.projection (nativeReplacementChainMap R X f))) n := by
  have h := nativeHypercohomologyAnyReplacementIso_naturality R X (toSource R X f)
    (replacement R X f) (nativePlusInjectiveComplex R X K) (arrow R X f)
    (nativeComplexInjectiveReplacementι R X K.obj (nativePlusLowerBound R X K))
    (RelativeConeProjection.projection (nativeReplacementChainMap R X f)) (square R X f) n
  rw [self R X K n] at h
  exact h

end CodexAIGC.RelativeConeReplacement
