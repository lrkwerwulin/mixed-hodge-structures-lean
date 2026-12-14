import CodexAIGCNativeComplexFunctorExtendIso
import CodexAIGCNativeDerivedGlobalSectionsReplacementIndependence

/-! Actual complex hypercohomology of a sheaf concentrated
in degree zero agrees with the independently constructed right-derived
object global sections. A true native injective resolution computes both. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def nativeSheafObjectAsBoundedComplex (S : ModuleSheaf R X) :
    CochainComplex.Plus (ModuleSheaf R X) :=
  ⟨((CochainComplex.single₀ (ModuleSheaf R X)).obj S).extend
      ComplexShape.embeddingUpNat, ⟨0, inferInstance⟩⟩

def nativeInjectiveResolutionExtendedComplex (S : ModuleSheaf R X) :
    CochainComplex (ModuleSheaf R X) ℤ :=
  (nativeInjectiveResolution R X S).cocomplex.extend ComplexShape.embeddingUpNat

instance (S : ModuleSheaf R X) :
    (nativeInjectiveResolutionExtendedComplex R X S).IsKInjective := by
  unfold nativeInjectiveResolutionExtendedComplex
  exact CochainComplex.isKInjective_of_injective _ 0

def nativeInjectiveResolutionExtendedι (S : ModuleSheaf R X) :
    (nativeSheafObjectAsBoundedComplex R X S).obj ⟶
      nativeInjectiveResolutionExtendedComplex R X S :=
  extendMap (nativeInjectiveResolution R X S).ι ComplexShape.embeddingUpNat

instance (S : ModuleSheaf R X) :
    QuasiIso (nativeInjectiveResolutionExtendedι R X S) :=
  inferInstanceAs (QuasiIso
    (extendMap (nativeInjectiveResolution R X S).ι ComplexShape.embeddingUpNat))

def nativeObjectComplexDerivedGlobalSectionsIso (S : ModuleSheaf R X) (n : ℕ) :
    (nativeHypercohomologyFunctor R X (n : ℤ)).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.obj
        (nativeSheafObjectAsBoundedComplex R X S)) ≅
      (nativeDerivedGlobalSections R X n).obj S :=
  nativeHypercohomologyAnyReplacementIso R X
      (nativeSheafObjectAsBoundedComplex R X S)
      (nativeInjectiveResolutionExtendedComplex R X S)
      (nativeInjectiveResolutionExtendedι R X S) (n : ℤ) ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.up ℤ) (n : ℤ)).mapIso
      (nativeFunctorMapComplexExtendIso (nativeGlobalSections R X)
        (nativeInjectiveResolution R X S).cocomplex ComplexShape.embeddingUpNat) ≪≫
    (nativeGlobalResolutionComplex R X S).extendHomologyIso
      ComplexShape.embeddingUpNat (show (n : ℤ) = (n : ℤ) from rfl) ≪≫
    (nativeDerivedGlobalSectionsComputedIso R X S n).symm

end CodexAIGC.MixedHodge.NativeModuleSheaves
