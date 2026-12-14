import CodexAIGCNativeFlatSheafExtension
import CodexAIGCNativeRestrictionGodementResolution
import CodexAIGCNativeGodementAugmentationMono
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.GodementFlatFieldInjectives

attribute [local instance] Classical.propDecidable

open CategoryTheory CategoryTheory.Limits HomologicalComplex
  MixedHodge.NativeGodement MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients

variable {R K : Type} [CommRing R] [Field K] (X : TopCat)

private theorem vectorSpace_injective (M : ModuleCat K) : Injective M where
  factors g f hf := by
    have hinj := (ModuleCat.mono_iff_injective f).1 hf
    obtain ⟨s, hs⟩ := f.hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
    refine ⟨ModuleCat.ofHom (g.hom ∘ₗ s), ?_⟩
    ext x
    exact congrArg g.hom (LinearMap.congr_fun hs x)

/-- Each term of the original field-valued Godement resolution is injective. -/
theorem field_term (A : ModuleSheaf K X) (n : ℕ) :
    Injective (((resolutionFunctor K X).obj A).X n) := by
  let B := (quotientIterFunctor K X n).obj A
  let family (x : X) := (pointFunctor K X x).obj B
  letI (x : X) : Injective (family x) := by
    let M := TopCat.Presheaf.stalk B.obj x
    change Injective ((skyscraperSheafFunctor (C := ModuleCat K) x).obj M)
    letI : Injective M := vectorSpace_injective M
    exact Functor.injective_obj (skyscraperSheafFunctor (C := ModuleCat K) x) M
  change Injective ((degreeZeroFunctor K X).obj B)
  exact Injective.of_iso (piObjIso (pointFunctor K X) B).symm inferInstance

/-- Flat restriction of coefficients retains termwise injectivity for the
original Godement complex, including any sheaf isomorphic to the restriction. -/
theorem restricted_term (f : R →+* K) (hf : f.Flat)
    (A : ModuleSheaf K X) (B : ModuleSheaf R X)
    (e : (restrict X f).obj A ≅ B) (n : ℕ) :
    Injective (((resolutionFunctor R X).obj B).X n) := by
  let G := restrict X f
  letI : G.PreservesInjectiveObjects := nativeFlatRestriction_preservesInjectiveObjects X f hf
  letI : Injective (((resolutionFunctor K X).obj A).X n) := field_term X A n
  let a := restrictGodementResolutionIso X f A ≪≫ (resolutionFunctor R X).mapIso e
  let b := (HomologicalComplex.eval (ModuleSheaf R X) (.up ℕ) n).mapIso a
  have h : Injective (G.obj (((resolutionFunctor K X).obj A).X n)) :=
    Functor.injective_obj G _
  exact Injective.of_iso b h

#print axioms field_term
#print axioms restricted_term

end CodexAIGC.GodementFlatFieldInjectives
