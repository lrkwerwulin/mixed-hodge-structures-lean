import CodexAIGCNativeFiniteFreeScalarDictionary
import CodexAIGCNativeSheafCoefficientFunctors

/-! Actual: native finite-free coefficient extension is
already a sheaf before sheafification. The genuine unit is therefore an
isomorphism, derived from a finite basis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeFiniteFreeCoefficients
open CategoryTheory TopologicalSpace
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)
  {ι : Type} [Fintype ι] (b : Module.Basis ι R (scalarModule f))
include b

lemma nativeExtensionPresheaf_isSheaf (A : NativeModuleSheaves.ModuleSheaf R X) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X)
      (A.obj ⋙ ModuleCat.extendScalars f) := by
  apply (Presheaf.isSheaf_iff_isSheaf_comp
    (Opens.grothendieckTopology X) (A.obj ⋙ ModuleCat.extendScalars f)
    (ModuleCat.restrictScalars f)).mpr
  let e := Functor.isoWhiskerLeft A.obj (restrictedTensorNatIso f)
  apply (Presheaf.isSheaf_of_iso_iff e).mpr
  exact FiniteFreeTensorRepresentation.tensorPresheaf_isSheaf b
    (Opens.grothendieckTopology X) A.obj A.property

lemma nativeExtension_toSheafify_isIso (A : NativeModuleSheaves.ModuleSheaf R X) :
    IsIso (toSheafify (Opens.grothendieckTopology X)
      (A.obj ⋙ ModuleCat.extendScalars f)) :=
  isIso_toSheafify _ (nativeExtensionPresheaf_isSheaf X f b A)

end CodexAIGC.MixedHodge.NativeFiniteFreeCoefficients

