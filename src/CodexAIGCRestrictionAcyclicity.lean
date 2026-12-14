import CodexAIGCNativeFlatHypercohomologyRestriction
import CodexAIGCNativeRestrictionIntegerGodement
import CodexAIGCNativeObjectComplexDerivedGlobalSectionsIso
import CodexAIGCNativeAcyclicFiniteSums

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.RestrictionAcyclicity
open CodexAIGC.MixedHodge.NativeModuleSheaves CodexAIGC.MixedHodge.NativeSheafCoefficients
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def objectIso (hf : f.Flat) (A : ModuleSheaf S X) (n : ℕ) :
    (nativeDerivedGlobalSections R X n).obj ((restrict X f).obj A) ≅
      (ModuleCat.restrictScalars f).obj ((nativeDerivedGlobalSections S X n).obj A) := by
  let C := nativeSheafObjectAsBoundedComplex S X A
  let E := nativeSheafObjectAsBoundedComplex R X ((restrict X f).obj A)
  let e : restrictPlus X f C ≅ E := ObjectProperty.isoMk _ ((restrictIntegerSingleNatIso X f).app A)
  let H := nativeHypercohomologyFunctor R X (n : ℤ)
  let Q := (CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q
  exact (nativeObjectComplexDerivedGlobalSectionsIso R X ((restrict X f).obj A) n).symm ≪≫
    H.mapIso (Q.mapIso e.symm) ≪≫ flatRestrictHypercohomologyIso X f hf C n ≪≫
      (ModuleCat.restrictScalars f).mapIso (nativeObjectComplexDerivedGlobalSectionsIso S X A n)

theorem of_restrict (hf : f.Flat) (A : ModuleSheaf S X)
    (hA : NativeGlobalSectionsAcyclic R X ((restrict X f).obj A)) :
    NativeGlobalSectionsAcyclic S X A := by
  intro n
  let U := ModuleCat.restrictScalars f
  have hz : IsZero (U.obj ((nativeDerivedGlobalSections S X (n+1)).obj A)) :=
    (hA n).of_iso (objectIso X f hf A (n+1)).symm
  apply (IsZero.iff_id_eq_zero _).2
  apply U.map_injective
  rw [U.map_id,U.map_zero]
  exact hz.eq_of_src _ _

end CodexAIGC.RestrictionAcyclicity
