import CodexAIGCNativeObjectShortExactComplexes
import CodexAIGCNativeObjectDerivedGlobalSectionsNaturality
import CodexAIGCNativeHypercohomologySourceCone
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

/-! Prepared, unverified: genuine connecting maps on object R^nΓ are
constructed through actual source short exact sequences, the cone QI, and
the proved object/complex carrier dictionary. No exactness condition is
part of this construction's inputs beyond the source short exact sequence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def nativeObjectSESFirstMap (S : ShortComplex (ModuleSheaf R X)) :=
  nativeSheafObjectAsBoundedComplexMap R X S.f

def nativeObjectSESConeProjection (S : ShortComplex (ModuleSheaf R X)) :
    nativeBoundedMappingCone R X (nativeObjectSESFirstMap R X S) ⟶
      nativeSheafObjectAsBoundedComplex R X S.X₃ :=
  ObjectProperty.homMk (CochainComplex.mappingCone.descShortComplex
    (nativeSheafObjectShortComplex R X S))

lemma nativeObjectSESConeProjection_quasiIso
    (S : ShortComplex (ModuleSheaf R X)) (hS : S.ShortExact) :
    QuasiIso (nativeObjectSESConeProjection R X S).hom :=
  CochainComplex.mappingCone.quasiIso_descShortComplex
    (nativeSheafObjectShortComplex_shortExact R X S hS)

def nativeObjectDerivedTriangleFirstIso
    (S : ShortComplex (ModuleSheaf R X)) (n : ℕ) :
    (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) (n : ℤ)).obj
      (nativeGlobalSectionsReplacementTriangle R X (nativeObjectSESFirstMap R X S)).obj₁ ≅
      (nativeDerivedGlobalSections R X n).obj S.X₁ :=
  (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) (n : ℤ)).mapIso
    ((nativeComplexDerivedGlobalSectionsFactors R X).app
      (nativeSheafObjectAsBoundedComplex R X S.X₁)).symm ≪≫
    nativeObjectComplexDerivedGlobalSectionsIso R X S.X₁ n

def nativeObjectDerivedTriangleThirdIso
    (S : ShortComplex (ModuleSheaf R X)) (hS : S.ShortExact) (n : ℕ) :
    (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) (n : ℤ)).obj
      (nativeGlobalSectionsReplacementTriangle R X (nativeObjectSESFirstMap R X S)).obj₃ ≅
      (nativeDerivedGlobalSections R X n).obj S.X₃ := by
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf R X)
  let a := nativeObjectSESConeProjection R X S
  letI : QuasiIso a.hom := nativeObjectSESConeProjection_quasiIso R X S hS
  letI : IsIso (W.Q.map a) := Localization.inverts W.Q W a
    (show QuasiIso a.hom from inferInstance)
  exact (nativeHypercohomologyReplacementConeIso R X (nativeObjectSESFirstMap R X S) (n : ℤ)).symm ≪≫
    (nativeHypercohomologyFunctor R X (n : ℤ)).mapIso (asIso (W.Q.map a)) ≪≫
      nativeObjectComplexDerivedGlobalSectionsIso R X S.X₃ n

def nativeObjectDerivedGlobalSectionsConnecting
    (S : ShortComplex (ModuleSheaf R X)) (hS : S.ShortExact) (n : ℕ) :
    (nativeDerivedGlobalSections R X n).obj S.X₃ ⟶
      (nativeDerivedGlobalSections R X (n+1)).obj S.X₁ :=
  (nativeObjectDerivedTriangleThirdIso R X S hS n).inv ≫
    (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).homologySequenceδ
      (nativeGlobalSectionsReplacementTriangle R X (nativeObjectSESFirstMap R X S))
      (n : ℤ) ((n+1 : ℕ) : ℤ) (by omega) ≫
    (nativeObjectDerivedTriangleFirstIso R X S (n+1)).hom

end CodexAIGC.MixedHodge.NativeModuleSheaves
