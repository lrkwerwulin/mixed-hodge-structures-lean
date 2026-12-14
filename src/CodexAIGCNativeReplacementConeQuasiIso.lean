import CodexAIGCNativeReplacementMappingCone
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-! Prepared and unverified: the actual homotopy-commuting replacement
square induces a genuine quasi-isomorphism of mapping cones. The proof uses
its full triangle map and the proved first two quasi-isomorphisms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Pretriangulated
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})
local instance : HasDerivedCategory (ModuleSheaf R X) :=
  HasDerivedCategory.standard (ModuleSheaf R X)

lemma nativeQh_quotient_isIso_iff
    {K L : CochainComplex (ModuleSheaf R X) ℤ} (f : K ⟶ L) :
    IsIso (DerivedCategory.Qh.map
      ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).map f)) ↔ QuasiIso f := by
  let eK := (DerivedCategory.quotientCompQhIso (ModuleSheaf R X)).app K
  let eL := (DerivedCategory.quotientCompQhIso (ModuleSheaf R X)).app L
  letI : IsIso eK.hom := eK.isIso_hom
  letI : IsIso eL.hom := eL.isIso_hom
  have hn := (DerivedCategory.quotientCompQhIso (ModuleSheaf R X)).hom.naturality f
  change DerivedCategory.Qh.map ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).map f) ≫ eL.hom = eK.hom ≫ DerivedCategory.Q.map f at hn
  constructor
  · intro hf
    letI := hf
    have h : IsIso (eK.hom ≫ DerivedCategory.Q.map f) := by
      rw [← hn]
      infer_instance
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleSheaf R X) f).mp
      ((isIso_comp_left_iff eK.hom (DerivedCategory.Q.map f)).mp h)
  · intro hf
    letI : QuasiIso f := hf
    letI : IsIso (DerivedCategory.Q.map f) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleSheaf R X) f).mpr hf
    have h : IsIso (DerivedCategory.Qh.map
        ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).map f) ≫ eL.hom) := by
      rw [hn]
      infer_instance
    exact (isIso_comp_right_iff _ eL.hom).mp h

def nativeReplacementConeArrow
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    CochainComplex.mappingCone f.hom ⟶ nativeReplacementCone R X f :=
  CochainComplex.mappingCone.mapOfHomotopy (nativeReplacementChainMap_homotopy R X f)

instance nativeReplacementConeArrow_quasiIso
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    QuasiIso (nativeReplacementConeArrow R X f) := by
  let τ := CochainComplex.mappingCone.trianglehMapOfHomotopy
    (nativeReplacementChainMap_homotopy R X f)
  let τ' := (DerivedCategory.Qh.mapTriangle).map τ
  have h₁ : IsIso τ'.hom₁ :=
    (nativeQh_quotient_isIso_iff R X
      (nativeComplexInjectiveReplacementι R X K.obj (nativePlusLowerBound R X K))).mpr
      inferInstance
  have h₂ : IsIso τ'.hom₂ :=
    (nativeQh_quotient_isIso_iff R X
      (nativeComplexInjectiveReplacementι R X L.obj (nativePlusLowerBound R X L))).mpr
      inferInstance
  have h₃ : IsIso τ'.hom₃ := isIso₃_of_isIso₁₂ τ'
    (DerivedCategory.Qh.map_distinguished _
      (HomotopyCategory.mappingCone_triangleh_distinguished f.hom))
    (DerivedCategory.Qh.map_distinguished _
      (HomotopyCategory.mappingCone_triangleh_distinguished (nativeReplacementChainMap R X f)))
    h₁ h₂
  exact (nativeQh_quotient_isIso_iff R X (nativeReplacementConeArrow R X f)).mp h₃

end CodexAIGC.MixedHodge.NativeModuleSheaves