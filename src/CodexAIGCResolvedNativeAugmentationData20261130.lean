import CodexAIGCResolvedNativeData20261130

/-! The existing resolved augmentation and presentation formulas, extracted
from the accepted combined increment without changing their bodies. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge NativeModuleSheaves
open PetersSteenbrink.Ch04

namespace ResolvedDirectImage
variable (R : Type) [CommRing R]

/-- The resolved pullback extends the original chain map through the
canonical total-Godement augmentations.  This follows from the existing
totalMap_augmentation and naturality, rather than a new choice of lift. -/
@[reassoc]
theorem pullback_augmentation {S T : TopCat} (f : S ⟶ T)
    {K : CochainComplex (ModuleSheaf R T) ℤ}
    {L : CochainComplex (ModuleSheaf R S) ℤ}
    (u : K ⟶ directImageComplex R f L) :
    (nativeGodementTotalAugmentation R T).app K ≫ pullback R f u =
      u ≫ directImageComplexMap R f
        ((nativeGodementTotalAugmentation R S).app L) := by
  let P := (TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)
  have hident :
      (mappedDirectImageIso R f L).inv ≫
        P.map ((nativeGodementTotalAugmentation R S).app L) ≫
        (mappedDirectImageIso R f
          ((NativeGodement.totalResolutionFunctor R S).obj L)).hom =
      directImageComplexMap R f
        ((nativeGodementTotalAugmentation R S).app L) := by
    apply HomologicalComplex.hom_ext
    intro n
    change 𝟙 _ ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          (((nativeGodementTotalAugmentation R S).app L).f n) ≫ 𝟙 _ =
      (TopCat.Sheaf.pushforward (ModuleCat R) f).map
        (((nativeGodementTotalAugmentation R S).app L).f n)
    simp only [Category.id_comp, Category.comp_id]
  calc
    (nativeGodementTotalAugmentation R T).app K ≫ pullback R f u =
        ((nativeGodementTotalAugmentation R T).app K ≫
          (NativeGodement.totalResolutionFunctor R T).map
            (u ≫ (mappedDirectImageIso R f L).inv)) ≫
          NativeGodement.DirectImageComparison.totalMap R f L ≫
          (mappedDirectImageIso R f
            ((NativeGodement.totalResolutionFunctor R S).obj L)).hom := by
      simp only [pullback, Category.assoc]
    _ = ((u ≫ (mappedDirectImageIso R f L).inv) ≫
          (nativeGodementTotalAugmentation R T).app (P.obj L)) ≫
          NativeGodement.DirectImageComparison.totalMap R f L ≫
          (mappedDirectImageIso R f
            ((NativeGodement.totalResolutionFunctor R S).obj L)).hom := by
      simpa only [Functor.id_map, P] using
        congrArg
          (fun v => v ≫ NativeGodement.DirectImageComparison.totalMap R f L ≫
            (mappedDirectImageIso R f
              ((NativeGodement.totalResolutionFunctor R S).obj L)).hom)
          ((nativeGodementTotalAugmentation R T).naturality
            (u ≫ (mappedDirectImageIso R f L).inv)).symm
    _ = u ≫ ((mappedDirectImageIso R f L).inv ≫
          P.map ((nativeGodementTotalAugmentation R S).app L) ≫
          (mappedDirectImageIso R f
            ((NativeGodement.totalResolutionFunctor R S).obj L)).hom) := by
      have haug :
          (nativeGodementTotalAugmentation R T).app (P.obj L) ≫
              NativeGodement.DirectImageComparison.totalMap R f L =
            P.map ((nativeGodementTotalAugmentation R S).app L) := by
        simpa only [P] using
          NativeGodement.DirectImageComparison.totalMap_augmentation R f L
      simpa only [Category.assoc] using
        congrArg
          (fun v => u ≫ (mappedDirectImageIso R f L).inv ≫ v ≫
            (mappedDirectImageIso R f
              ((NativeGodement.totalResolutionFunctor R S).obj L)).hom)
          haug
    _ = u ≫ directImageComplexMap R f
          ((nativeGodementTotalAugmentation R S).app L) := by rw [hident]

end ResolvedDirectImage

namespace LogPairLevel
variable {Y : TopCat} (L : LogPairLevel Y)

/-- This is the complex already used by the existing derived bifiltered
pushforward, before any assertion about its mixed Hodge properties. -/
theorem derivedNative_eq_derivedBifilteredPush :
    L.derivedNative =
      (derivedBifilteredPush L.augmentation
        (logBifiltered L.compactification.divisor.analytic)).complex := rfl

/-- Resolve after taking the original level complex, then push forward
its canonical augmentation.  This is a specified map, not an assertion
that ordinary augmentation pushforward preserves quasi-isomorphisms. -/
def nativeToDerived : L.pushforwardNative ⟶ L.derivedNative :=
  L.nativeDirectImageIso.hom ≫
    directImageComplexMap ℂ L.augmentation
      ((nativeGodementTotalAugmentation ℂ L.compactification.ambient.analytic.space).app
        (logarithmicDeRham L.compactification.divisor.analytic))

/-- Each component is exactly the augmentation pushforward of the
existing total-Godement augmentation component. -/
@[simp]
theorem nativeToDerived_f (n : ℤ) :
    L.nativeToDerived.f n =
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) L.augmentation).map
        (((nativeGodementTotalAugmentation ℂ
          L.compactification.ambient.analytic.space).app
            (logarithmicDeRham L.compactification.divisor.analytic)).f n) := by
  change 𝟙 _ ≫ _ = _
  exact Category.id_comp _

end LogPairLevel
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

