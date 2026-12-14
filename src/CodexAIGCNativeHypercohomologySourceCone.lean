import CodexAIGCNativeReplacementConeQuasiIso
import CodexAIGCNativeHypercohomologyConeEpimorphism
import CodexAIGCNativeDerivedGlobalSectionsReplacementIndependence

/-! Prepared: the actual source cone is bounded below and its genuine
hypercohomology computes the global-sections replacement cone. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def nativeBoundedMappingCone
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    CochainComplex.Plus (ModuleSheaf R X) :=
  ⟨CochainComplex.mappingCone f.hom, ⟨min (nativePlusLowerBound R X K - 1)
    (nativePlusLowerBound R X L), CochainComplex.isStrictlyGE_mappingCone f.hom
    (nativePlusLowerBound R X K) (nativePlusLowerBound R X L) _
    (by omega) (min_le_right _ _)⟩⟩

def nativeHypercohomologyReplacementConeIso
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) (n : ℤ) :
    (nativeHypercohomologyFunctor R X n).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.obj (nativeBoundedMappingCone R X f)) ≅
    (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) n).obj
      (nativeGlobalSectionsReplacementTriangle R X f).obj₃ :=
  (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) n).mapIso
    (nativeComplexDerivedGlobalSectionsAnyReplacementIso R X
      (nativeBoundedMappingCone R X f) (nativeReplacementCone R X f)
      (nativeReplacementConeArrow R X f) ≪≫
      (((nativeGlobalSections R X).mapHomotopyCategoryFactors (.up ℤ)).app
        (nativeReplacementCone R X f)).symm)

lemma nativeHypercohomology_map_epi_of_cone_zero
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) (n : ℤ)
    (hz : IsZero ((nativeHypercohomologyFunctor R X n).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.obj
        (nativeBoundedMappingCone R X f)))) :
    Epi ((nativeHypercohomologyFunctor R X n).map
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.map f)) :=
  nativeHypercohomology_map_epi_of_replacementCone_zero R X f n
    (IsZero.of_iso hz (nativeHypercohomologyReplacementConeIso R X f n).symm)

end CodexAIGC.MixedHodge.NativeModuleSheaves
