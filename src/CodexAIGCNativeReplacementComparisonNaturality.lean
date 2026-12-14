import CodexAIGCNativeDerivedGlobalSectionsReplacementIndependence
import CodexAIGCNativeBoundedBelowReplacementArrows

/-! Prepared and unverified: comparison with arbitrary actual K-injective
replacements is natural for genuine chain-level commuting squares. The
coherence is derived through Qh hom-set injectivity; no output cohomology
square is added as a hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})
local instance : HasDerivedCategory (ModuleSheaf R X) :=
  HasDerivedCategory.standard (ModuleSheaf R X)

lemma nativeQuotientDerivedMap_formula
    {J L : CochainComplex (ModuleSheaf R X) ℤ} (g : J ⟶ L) :
    DerivedCategory.Qh.map ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).map g) =
      ((DerivedCategory.quotientCompQhIso (ModuleSheaf R X)).app J).hom ≫
        DerivedCategory.Q.map g ≫
        ((DerivedCategory.quotientCompQhIso (ModuleSheaf R X)).app L).inv := by
  have h := (DerivedCategory.quotientCompQhIso (ModuleSheaf R X)).hom.naturality g
  calc
    _ = (DerivedCategory.Qh.map
        ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).map g) ≫
          ((DerivedCategory.quotientCompQhIso (ModuleSheaf R X)).app L).hom) ≫
        ((DerivedCategory.quotientCompQhIso (ModuleSheaf R X)).app L).inv := by simp
    _ = _ := by
      convert congrArg (fun t => t ≫ ((DerivedCategory.quotientCompQhIso (ModuleSheaf R X)).app L).inv) h using 1 <;>
        simp only [Functor.comp_map, Category.assoc] <;> rfl

lemma nativeReplacementHomotopyIso_Qh_hom
    (K : CochainComplex.Plus (ModuleSheaf R X))
    (J : CochainComplex (ModuleSheaf R X) ℤ) [J.IsKInjective]
    (u : K.obj ⟶ J) [QuasiIso u] :
    DerivedCategory.Qh.map (nativeReplacementHomotopyIso R X K J u).hom =
      (nativePlusReplacementDerivedIso R X K).inv ≫ DerivedCategory.Q.map u ≫
        ((DerivedCategory.quotientCompQhIso (ModuleSheaf R X)).app J).inv :=
  nativeKInjectiveHomEquiv_symm_map R X _ _ _

lemma nativeReplacementHomotopyIso_naturality
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L)
    (J₁ J₂ : CochainComplex (ModuleSheaf R X) ℤ) [J₁.IsKInjective] [J₂.IsKInjective]
    (u₁ : K.obj ⟶ J₁) (u₂ : L.obj ⟶ J₂) [QuasiIso u₁] [QuasiIso u₂]
    (g : J₁ ⟶ J₂) (square : f.hom ≫ u₂ = u₁ ≫ g) :
    nativePlusInjectiveHomotopyMap R X f ≫ (nativeReplacementHomotopyIso R X L J₂ u₂).hom =
      (nativeReplacementHomotopyIso R X K J₁ u₁).hom ≫
        (HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).map g := by
  apply (CochainComplex.IsKInjective.Qh_map_bijective _ J₂).injective
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    nativePlusInjectiveHomotopyMap_Qh, nativeReplacementHomotopyIso_Qh_hom,
    nativeReplacementHomotopyIso_Qh_hom, nativeQuotientDerivedMap_formula]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  have hs := congrArg (fun t => (nativePlusReplacementDerivedIso R X K).inv ≫ t ≫
    ((DerivedCategory.quotientCompQhIso (ModuleSheaf R X)).app J₂).inv)
    (congrArg DerivedCategory.Q.map square)
  simpa only [Functor.map_comp, Category.assoc] using hs

end CodexAIGC.MixedHodge.NativeModuleSheaves