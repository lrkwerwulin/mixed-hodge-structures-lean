import CodexAIGCNativeAcyclicTermQuasiIsomorphisms
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-! Prepared, unverified: B.18 computes actual RΓ in the derived category
by a bounded-below complex with Γ-acyclic terms. The Γ replacement arrow
is a QI; no homotopy equivalence of arbitrary Γ-acyclic terms is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})
local instance : HasDerivedCategory (ModuleCat.{u} R) :=
  HasDerivedCategory.standard (ModuleCat.{u} R)

def nativeAcyclicComplexGlobalSectionsDerivedIso
    (K : CochainComplex.Plus (ModuleSheaf R X))
    (hK : ∀ i, NativeGlobalSectionsAcyclic R X (K.obj.X i)) :
    DerivedCategory.Qh.obj ((nativeComplexDerivedGlobalSections R X).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.obj K)) ≅
    DerivedCategory.Q.obj
      (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).obj K.obj) := by
  let I : CochainComplex.Plus (ModuleSheaf R X) :=
    ⟨nativePlusInjectiveComplex R X K, ⟨nativePlusLowerBound R X K - 1, inferInstance⟩⟩
  let a : K ⟶ I := ObjectProperty.homMk
    (nativeComplexInjectiveReplacementι R X K.obj (nativePlusLowerBound R X K))
  letI : QuasiIso a.hom := by
    change QuasiIso (nativeComplexInjectiveReplacementι R X K.obj (nativePlusLowerBound R X K))
    infer_instance
  have hI : ∀ i, NativeGlobalSectionsAcyclic R X (I.obj.X i) := by
    intro i n
    exact nativeHigherGlobalSections_injective R X _ n
  let g := ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map a.hom
  letI : QuasiIso g := nativeGlobalSections_map_quasiIso_of_acyclic_terms R X a hK hI
  exact DerivedCategory.Qh.mapIso (nativeComplexDerivedGlobalSectionsComputedIso R X K) ≪≫
    (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).app _ ≪≫
    (asIso (DerivedCategory.Q.map g)).symm

end CodexAIGC.MixedHodge.NativeModuleSheaves
