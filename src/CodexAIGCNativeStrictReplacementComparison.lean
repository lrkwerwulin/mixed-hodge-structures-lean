import CodexAIGCStrictInjectiveLift
import CodexAIGCKInjectiveFunctorQuasiIso
import CodexAIGCNativeHypercohomologyAnyReplacementNaturality
import CodexAIGCNativeReplacementComparisonIdentity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.NativeStrictReplacementComparison
open MixedHodge.NativeModuleSheaves
variable (R : Type) [CommRing R] (X : TopCat)

def chosenPlus (C : CochainComplex.Plus (ModuleSheaf R X)) : CochainComplex.Plus (ModuleSheaf R X) := by
  let N := nativePlusLowerBound R X C
  letI : C.obj.IsStrictlyGE N := nativePlusLowerBound_isStrictlyGE R X C
  exact ⟨nativePlusInjectiveComplex R X C,
    ⟨N-1,nativeComplexInjectiveReplacement_isStrictlyGE R X C.obj N⟩⟩

def augmentation (C : CochainComplex.Plus (ModuleSheaf R X)) : C ⟶ chosenPlus R X C := by
  letI : C.obj.IsStrictlyGE (nativePlusLowerBound R X C) := Classical.choose_spec C.property
  exact ObjectProperty.homMk (nativeComplexInjectiveReplacementι R X C.obj (nativePlusLowerBound R X C))

instance augmentation_mono (C : CochainComplex.Plus (ModuleSheaf R X)) : Mono (augmentation R X C) := by
  letI : C.obj.IsStrictlyGE (nativePlusLowerBound R X C) := Classical.choose_spec C.property
  haveI : Mono (augmentation R X C).hom := by
    change Mono (nativeComplexInjectiveReplacementι R X C.obj (nativePlusLowerBound R X C))
    infer_instance
  exact (CochainComplex.Plus.mono_iff (augmentation R X C)).mpr inferInstance

instance augmentation_quasiIso (C : CochainComplex.Plus (ModuleSheaf R X)) :
    QuasiIso (augmentation R X C).hom := by
  letI : C.obj.IsStrictlyGE (nativePlusLowerBound R X C) := Classical.choose_spec C.property
  change QuasiIso (nativeComplexInjectiveReplacementι R X C.obj (nativePlusLowerBound R X C))
  infer_instance

theorem exists_comparison (C J : CochainComplex.Plus (ModuleSheaf R X))
    [∀ i : ℤ,Injective (J.obj.X i)] (u : C ⟶ J) [QuasiIso u.hom] :
    ∃ g : chosenPlus R X C ⟶ J, augmentation R X C ≫ g=u ∧ QuasiIso g.hom := by
  obtain ⟨g,hg⟩ := StrictInjectiveLift.exists_lift (augmentation R X C) u
  haveI : QuasiIso ((augmentation R X C).hom ≫ g.hom) := by
    change QuasiIso (augmentation R X C ≫ g).hom
    rw [hg]
    infer_instance
  exact ⟨g,hg,quasiIso_of_comp_left (augmentation R X C).hom g.hom⟩

end CodexAIGC.NativeStrictReplacementComparison
