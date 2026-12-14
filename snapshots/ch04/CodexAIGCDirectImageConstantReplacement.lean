import CodexAIGCDirectImageAlternativeReplacement
import CodexAIGCPetersSteenbrinkCh04TopologicalCohomologyCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.DirectImageConstantReplacement
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.NativeSheafCoefficients MixedHodge.PetersSteenbrink.Ch04
variable (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)

theorem square (J : CochainComplex.Plus (ModuleSheaf R S))
    [∀ i : ℤ,Injective (J.obj.X i)] (u : constantPlus R S ⟶ J) [QuasiIso u.hom] :
    (constantToDerivedDirectImage R f).hom ≫
      (DirectImageAlternativeReplacement.targetArrow R f (constantPlus R S) J u).hom =
      Classical.choose (exists_constantDirectImageComplex R f) ≫ directImageComplexMap R f u.hom := by
  let c : nativePlusInjectiveComplex R S (constantPlus R S) ⟶ J.obj :=
    (NativeStrictReplacementNormalization.comparison R S (constantPlus R S) J u).hom
  have hc := congrArg (fun m => m.hom)
    (NativeStrictReplacementNormalization.augmentation_comp R S (constantPlus R S) J u)
  change injectiveAugmentation R S (constantPlus R S) ≫ c = u.hom at hc
  change (Classical.choose (exists_constantDirectImageComplex R f) ≫
    directImageComplexMap R f (injectiveAugmentation R S (constantPlus R S))) ≫
    directImageComplexMap R f c = _
  rw [Category.assoc,← DirectImageComposition.map_comp,hc]

end CodexAIGC.DirectImageConstantReplacement
