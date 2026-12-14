import CodexAIGCDirectImageCochainFunctor
import CodexAIGCNativeStrictReplacementNormalization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory HomologicalComplex

namespace CodexAIGC.DirectImageResolutionTransfer

open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04

variable (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)

set_option maxHeartbeats 850000 in
/-- The canonical direct-image comparison may be checked using a second
resolution through its specified map. The square uses a strict lift into
the chosen injective replacement. -/
theorem quasiIso {A B : CochainComplex.Plus (ModuleSheaf R S)}
    (u : A.obj ⟶ B.obj) [QuasiIso u]
    (hImage : QuasiIso (directImageComplexMap R f u))
    (hB : QuasiIso (directImageToDerived R f B)) :
    QuasiIso (directImageToDerived R f A) := by
  let F := DirectImageCochainFunctor.functor R f
  let I := NativeStrictReplacementComparison.chosenPlus R S A
  let J := NativeStrictReplacementComparison.chosenPlus R S B
  let a := NativeStrictReplacementComparison.augmentation R S A
  let b := NativeStrictReplacementComparison.augmentation R S B
  letI : B.obj.IsStrictlyGE (nativePlusLowerBound R S B) :=
    nativePlusLowerBound_isStrictlyGE R S B
  letI (n : ℤ) : Injective (J.obj.X n) := by
    change Injective ((nativePlusInjectiveComplex R S B).X n)
    exact nativeComplexInjectiveReplacement_degree_injective R S B.obj
      (nativePlusLowerBound R S B) n
  let v : A ⟶ J := ObjectProperty.homMk (u ≫ b.hom)
  letI : QuasiIso v.hom := by
    change QuasiIso (u ≫ b.hom)
    infer_instance
  let g : I ⟶ J := NativeStrictReplacementNormalization.comparison R S A J v
  letI : I.obj.IsKInjective := NativeStrictReplacementNormalization.chosen_kInjective R S A
  letI : J.obj.IsKInjective := NativeStrictReplacementNormalization.chosen_kInjective R S B
  letI : QuasiIso g.hom := NativeStrictReplacementNormalization.comparison_quasiIso R S A J v
  letI : QuasiIso (F.map g.hom) := DirectImageCochainFunctor.map_quasiIso R f g.hom
  letI : QuasiIso (F.map u) := hImage
  letI : QuasiIso (F.map b.hom) := hB
  have hSquare : F.map a.hom ≫ F.map g.hom = F.map u ≫ F.map b.hom := by
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg (fun w : A ⟶ J => F.map w.hom)
      (NativeStrictReplacementNormalization.augmentation_comp R S A J v)
  change QuasiIso (F.map a.hom)
  letI : QuasiIso (F.map a.hom ≫ F.map g.hom) := by
    rw [hSquare]
    infer_instance
  exact quasiIso_of_comp_right (F.map a.hom) (F.map g.hom)

#print axioms quasiIso

end CodexAIGC.DirectImageResolutionTransfer