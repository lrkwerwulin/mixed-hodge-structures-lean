import CodexAIGCNativeBoundedBelowResolutionFunctor

/-! Prepared and unverified: the actual chosen replacement inclusions form
a natural transformation in the homotopy category. Arrow coherence is
proved through K-injective hom-set injectivity and the actual Q/Qh square;
object isomorphisms alone are not treated as arrow comparisons. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})
local instance : HasDerivedCategory (ModuleSheaf R X) :=
  HasDerivedCategory.standard (ModuleSheaf R X)

def nativePlusReplacementHomotopyArrow
    (K : CochainComplex.Plus (ModuleSheaf R X)) :
    (HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).obj K.obj ⟶
      nativePlusInjectiveHomotopyObj R X K :=
  (HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).map
    (nativeComplexInjectiveReplacementι R X K.obj (nativePlusLowerBound R X K))

lemma nativePlusReplacementHomotopyArrow_Qh
    (K : CochainComplex.Plus (ModuleSheaf R X)) :
    DerivedCategory.Qh.map (nativePlusReplacementHomotopyArrow R X K) =
      ((DerivedCategory.quotientCompQhIso (ModuleSheaf R X)).app K.obj).hom ≫
        (nativePlusReplacementDerivedIso R X K).hom := by
  let ι := nativeComplexInjectiveReplacementι R X K.obj (nativePlusLowerBound R X K)
  let e := (DerivedCategory.quotientCompQhIso (ModuleSheaf R X)).app
    (nativePlusInjectiveComplex R X K)
  have h := (DerivedCategory.quotientCompQhIso (ModuleSheaf R X)).hom.naturality ι
  change DerivedCategory.Qh.map
    ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).map ι) = _
  calc
    _ = (DerivedCategory.Qh.map
        ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).map ι) ≫ e.hom) ≫ e.inv := by simp
    _ = (((DerivedCategory.quotientCompQhIso (ModuleSheaf R X)).app K.obj).hom ≫
        DerivedCategory.Q.map ι) ≫ e.inv := by
      exact congrArg (fun t => t ≫ e.inv) h
    _ = _ := rfl

lemma nativePlusReplacementHomotopyArrow_naturality
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    (HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).map f.hom ≫
      nativePlusReplacementHomotopyArrow R X L =
    nativePlusReplacementHomotopyArrow R X K ≫ nativePlusInjectiveHomotopyMap R X f := by
  apply (CochainComplex.IsKInjective.Qh_map_bijective _
    (nativePlusInjectiveComplex R X L)).injective
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    nativePlusReplacementHomotopyArrow_Qh, nativePlusReplacementHomotopyArrow_Qh,
    nativePlusInjectiveHomotopyMap_Qh]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have h := (DerivedCategory.quotientCompQhIso (ModuleSheaf R X)).hom.naturality f.hom
  convert congrArg (fun t => t ≫ (nativePlusReplacementDerivedIso R X L).hom) h using 1 <;>
    simp only [CategoryTheory.Functor.comp_map, Category.assoc] <;> rfl

def nativePlusReplacementHomotopyNatTrans :
    CochainComplex.Plus.ι (ModuleSheaf R X) ⋙
      HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ) ⟶
    nativeBoundedBelowResolutionFunctor R X where
  app := nativePlusReplacementHomotopyArrow R X
  naturality := by
    intro K L f
    exact nativePlusReplacementHomotopyArrow_naturality R X f

end CodexAIGC.MixedHodge.NativeModuleSheaves