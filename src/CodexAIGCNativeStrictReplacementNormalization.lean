import CodexAIGCNativeStrictReplacementComparison

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.NativeStrictReplacementNormalization
open MixedHodge.NativeModuleSheaves NativeStrictReplacementComparison
variable (R : Type) [CommRing R] (X : TopCat)

instance chosen_kInjective (C : CochainComplex.Plus (ModuleSheaf R X)) :
    (chosenPlus R X C).obj.IsKInjective := by
  letI : C.obj.IsStrictlyGE (nativePlusLowerBound R X C) := nativePlusLowerBound_isStrictlyGE R X C
  change (nativePlusInjectiveComplex R X C).IsKInjective
  infer_instance

def comparison (C J : CochainComplex.Plus (ModuleSheaf R X))
    [∀ i : ℤ,Injective (J.obj.X i)] (u : C ⟶ J) [QuasiIso u.hom] :=
  Classical.choose (exists_comparison R X C J u)

theorem augmentation_comp (C J : CochainComplex.Plus (ModuleSheaf R X))
    [∀ i : ℤ,Injective (J.obj.X i)] (u : C ⟶ J) [QuasiIso u.hom] :
    augmentation R X C ≫ comparison R X C J u=u :=
  (Classical.choose_spec (exists_comparison R X C J u)).1

instance comparison_quasiIso (C J : CochainComplex.Plus (ModuleSheaf R X))
    [∀ i : ℤ,Injective (J.obj.X i)] (u : C ⟶ J) [QuasiIso u.hom] :
    QuasiIso (comparison R X C J u).hom :=
  (Classical.choose_spec (exists_comparison R X C J u)).2

theorem self (C : CochainComplex.Plus (ModuleSheaf R X)) (n : ℤ) :
    nativeHypercohomologyAnyReplacementIso R X C (chosenPlus R X C).obj (augmentation R X C).hom n =
      nativeHypercohomologyComputedIso R X C n := by
  letI : C.obj.IsStrictlyGE (nativePlusLowerBound R X C) := nativePlusLowerBound_isStrictlyGE R X C
  change nativeHypercohomologyAnyReplacementIso R X C (nativePlusInjectiveComplex R X C)
    (nativeComplexInjectiveReplacementι R X C.obj (nativePlusLowerBound R X C)) n = _
  dsimp only [nativeHypercohomologyAnyReplacementIso,nativeHypercohomologyComputedIso]
  rw [nativeAnyReplacementIso_self]
  rfl

theorem normalized (C J : CochainComplex.Plus (ModuleSheaf R X))
    [∀ i : ℤ,Injective (J.obj.X i)] [J.obj.IsKInjective]
    (u : C ⟶ J) [QuasiIso u.hom] (n : ℤ) :
    (nativeHypercohomologyComputedIso R X C n).hom ≫ homologyMap
        (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map (comparison R X C J u).hom) n =
      (nativeHypercohomologyAnyReplacementIso R X C J.obj u.hom n).hom := by
  have hs : (𝟙 C : C ⟶ C).hom ≫ u.hom = (augmentation R X C).hom ≫ (comparison R X C J u).hom := by
    change (𝟙 C.obj) ≫ u.hom = _
    rw [Category.id_comp]
    exact (congrArg (fun m : C ⟶ J => m.hom) (augmentation_comp R X C J u)).symm
  have hn := nativeHypercohomologyAnyReplacementIso_naturality R X (𝟙 C)
    (chosenPlus R X C).obj J.obj (augmentation R X C).hom u.hom
    (comparison R X C J u).hom hs n
  rw [self R X C n] at hn
  simpa only [CategoryTheory.Functor.map_id,Category.id_comp] using hn.symm

end CodexAIGC.NativeStrictReplacementNormalization
