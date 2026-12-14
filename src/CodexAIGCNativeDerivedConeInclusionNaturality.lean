import CodexAIGCNativeDerivedReplacementMapNaturality
import CodexAIGCNativeReplacementComparisonIdentity
import CodexAIGCNativeHypercohomologySourceCone

/-! Prepared, unverified: actual RΓ of the source cone inclusion is
identified with the genuine inclusion in the global-sections replacement
triangle, using the strict second square of mapOfHomotopy. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def nativeBoundedMappingConeInr
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    L ⟶ nativeBoundedMappingCone R X f :=
  ObjectProperty.homMk (CochainComplex.mappingCone.inr f.hom)

def nativeDerivedReplacementConeIso
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    (nativeComplexDerivedGlobalSections R X).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.obj
        (nativeBoundedMappingCone R X f)) ≅
      (nativeGlobalSectionsReplacementTriangle R X f).obj₃ :=
  nativeComplexDerivedGlobalSectionsAnyReplacementIso R X
    (nativeBoundedMappingCone R X f) (nativeReplacementCone R X f)
    (nativeReplacementConeArrow R X f) ≪≫
    (((nativeGlobalSections R X).mapHomotopyCategoryFactors (.up ℤ)).app
      (nativeReplacementCone R X f)).symm

lemma nativeDerivedReplacementConeInr_square
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    (nativeComplexDerivedGlobalSections R X).map
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.map
        (nativeBoundedMappingConeInr R X f)) ≫
      (nativeDerivedReplacementConeIso R X f).hom =
    ((nativeComplexDerivedGlobalSectionsFactors R X).app L).hom ≫
      (nativeGlobalSectionsReplacementTriangle R X f).mor₂ := by
  let j := CochainComplex.mappingCone.inr (nativeReplacementChainMap R X f)
  have hs : (nativeBoundedMappingConeInr R X f).hom ≫
      nativeReplacementConeArrow R X f =
    nativeComplexInjectiveReplacementι R X L.obj (nativePlusLowerBound R X L) ≫ j :=
    CochainComplex.mappingCone.triangleMapOfHomotopy_comm₂
      (nativeReplacementChainMap_homotopy R X f)
  have h := nativeComplexDerivedGlobalSectionsAnyReplacementIso_naturality R X
    (nativeBoundedMappingConeInr R X f) (nativePlusInjectiveComplex R X L)
    (nativeReplacementCone R X f)
    (nativeComplexInjectiveReplacementι R X L.obj (nativePlusLowerBound R X L))
    (nativeReplacementConeArrow R X f) j hs
  rw [nativeAnyReplacementIso_self] at h
  have hj := ((nativeGlobalSections R X).mapHomotopyCategoryFactors (.up ℤ)).hom.naturality j
  simp only [Functor.comp_map] at hj
  have h₁ := congrArg (fun t => t ≫
    (((nativeGlobalSections R X).mapHomotopyCategoryFactors (.up ℤ)).app
      (nativeReplacementCone R X f)).inv) h
  have h₂ := congrArg (fun t => ((nativeComplexDerivedGlobalSectionsFactors R X).app L).hom ≫ t ≫
    (((nativeGlobalSections R X).mapHomotopyCategoryFactors (.up ℤ)).app
      (nativeReplacementCone R X f)).inv) hj.symm
  simp only [nativeComplexDerivedGlobalSectionsComputedIso, Iso.trans_hom,
    Category.assoc] at h₁
  simp only [Category.assoc] at h₂
  convert h₁.trans h₂ using 1
  all_goals try simp only [nativeDerivedReplacementConeIso, Iso.trans_hom, Iso.symm_hom]
  all_goals rfl

end CodexAIGC.MixedHodge.NativeModuleSheaves
