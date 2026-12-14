import CodexAIGCConstantDirectImageMate
import CodexAIGCDirectImageConstantReplacement

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.ProperBaseChange

variable (R : Type) [CommRing R] {S T : TopCat}

/-- Compute the original ordinary pullback using injective replacements
and a cochain representative respecting the normalized constant unit. -/
theorem ordinaryPullback_injectiveModels (f : S ⟶ T)
    (I : CochainComplex.Plus (ModuleSheaf R T)) (J : CochainComplex.Plus (ModuleSheaf R S))
    [I.obj.IsKInjective] [J.obj.IsKInjective] [∀ i : ℤ, Injective (J.obj.X i)]
    (a : constantPlus R T ⟶ I) (b : constantPlus R S ⟶ J)
    [QuasiIso a.hom] [QuasiIso b.hom]
    (u : I.obj ⟶ directImageComplex R f J.obj)
    (h : a.hom ≫ u =
      Classical.choose (exists_constantDirectImageComplex R f) ≫ directImageComplexMap R f b.hom)
    (n : ℤ) :
    ordinaryContinuousPullback R f n ≫
      (nativeHypercohomologyAnyReplacementIso R S (constantPlus R S) J.obj b.hom n).hom =
    (nativeHypercohomologyAnyReplacementIso R T (constantPlus R T) I.obj a.hom n).hom ≫
      homologyMap (((nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)).map u) n ≫
      homologyMap (globalPushforwardComplexIso R f J.obj).hom n := by
  unfold ordinaryContinuousPullback
  rw [Category.assoc]
  exact CodexAIGC.DirectImageAlternativeReplacement.formula R f
    (constantPlus R T) (constantPlus R S) I J a b (constantToDerivedDirectImage R f)
    u ((CodexAIGC.DirectImageConstantReplacement.square R f J b).trans h.symm) n

#print axioms ordinaryPullback_injectiveModels

end CodexAIGC.ProperBaseChange
