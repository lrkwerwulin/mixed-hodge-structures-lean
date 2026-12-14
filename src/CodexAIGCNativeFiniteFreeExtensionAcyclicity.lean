import CodexAIGCNativeFiniteFreeDerivedRestriction

/-! Actual: restricted finite-free extension of an injective
sheaf is genuinely injective. This yields Gamma-acyclicity of the actual
extended sheaf via the constructed derived restriction comparison. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits TopologicalSpace
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)
  {ι : Type} [Fintype ι]
  (b : Module.Basis ι R (NativeFiniteFreeCoefficients.scalarModule f))
include b

def finiteTensorSelfAdjunction :
    FiniteFreeTensorRepresentation.tensorFunctor
        (R := R) (S := NativeFiniteFreeCoefficients.scalarModule f) ⊣
      FiniteFreeTensorRepresentation.tensorFunctor
        (R := R) (S := NativeFiniteFreeCoefficients.scalarModule f) :=
  (FiniteFreeTensorRepresentation.powerAdjunction (R := R) (ι := ι)).ofNatIsoLeft
    (FiniteFreeTensorRepresentation.tensorPowerNatIso b).symm |>.ofNatIsoRight
      (FiniteFreeTensorRepresentation.tensorPowerNatIso b).symm

def finiteTensorSheafFunctor : NativeModuleSheaves.ModuleSheaf R X ⥤
    NativeModuleSheaves.ModuleSheaf R X := by
  letI := FiniteFreeTensorRepresentation.tensorFunctor_preservesLimits b
  exact sheafCompose (Opens.grothendieckTopology X)
    (FiniteFreeTensorRepresentation.tensorFunctor
      (R := R) (S := NativeFiniteFreeCoefficients.scalarModule f))

lemma finiteTensorSheaf_preservesInjectiveObjects :
    (finiteTensorSheafFunctor X f b).PreservesInjectiveObjects := by
  let T := FiniteFreeTensorRepresentation.tensorFunctor
    (R := R) (S := NativeFiniteFreeCoefficients.scalarModule f)
  letI : PreservesLimitsOfSize.{0,0} T :=
    FiniteFreeTensorRepresentation.tensorFunctor_preservesLimits b
  let L := Sheaf.composeAndSheafify (Opens.grothendieckTopology X) T
  letI : PreservesFiniteLimits L := by
    unfold L Sheaf.composeAndSheafify
    infer_instance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Sheaf.adjunction (Opens.grothendieckTopology X) (finiteTensorSelfAdjunction f b))

def restrictedExtensionTensorSheafIso (A : NativeModuleSheaves.ModuleSheaf R X) :
    (restrict X f).obj ((extend X f).obj A) ≅
      (finiteTensorSheafFunctor X f b).obj A := by
  letI := NativeFiniteFreeCoefficients.nativeExtension_toSheafify_isIso X f b A
  let e := Functor.isoWhiskerRight
    (asIso (toSheafify (Opens.grothendieckTopology X)
      (A.obj ⋙ ModuleCat.extendScalars f))).symm (ModuleCat.restrictScalars f) ≪≫
    Functor.isoWhiskerLeft A.obj (NativeFiniteFreeCoefficients.restrictedTensorNatIso f)
  exact ObjectProperty.isoMk _ e

lemma restrictedExtension_injective (I : NativeModuleSheaves.ModuleSheaf R X)
    [Injective I] : Injective ((restrict X f).obj ((extend X f).obj I)) := by
  letI := finiteTensorSheaf_preservesInjectiveObjects X f b
  exact Injective.of_iso (restrictedExtensionTensorSheafIso X f b I).symm inferInstance

lemma extendedInjective_higherGamma_isZero (I : NativeModuleSheaves.ModuleSheaf R X)
    [Injective I] (n : ℕ) :
    IsZero ((NativeModuleSheaves.nativeDerivedGlobalSections S X (n+1)).obj
      ((extend X f).obj I)) := by
  letI := restrictedExtension_injective X f b I
  have hR : IsZero ((NativeModuleSheaves.nativeDerivedGlobalSections R X (n+1)).obj
      ((restrict X f).obj ((extend X f).obj I))) := by
    exact NativeModuleSheaves.nativeHigherGlobalSections_injective R X _ n
  have hU := IsZero.of_iso hR
    (restrictDerivedGlobalSectionsComputedIso X f b ((extend X f).obj I) (n+1)).symm
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (ModuleCat.restrictScalars f).map_injective
  rw [(ModuleCat.restrictScalars f).map_id, Functor.map_zero]
  exact (IsZero.iff_id_eq_zero _).mp hU

end CodexAIGC.MixedHodge.NativeSheafCoefficients



