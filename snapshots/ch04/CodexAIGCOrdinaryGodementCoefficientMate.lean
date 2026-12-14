import CodexAIGCGodementCoefficientNormalization
import CodexAIGCNativeFlatHypercohomologyRestrictionNaturality

/-! The coefficient comparison on ordinary cohomology agrees with the
mate of the direct Godement coefficient map over the same space. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory

namespace CodexAIGC.OrdinaryGodementCoefficientMate

open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.Comparison

variable {R S : Type} [CommRing R] [CommRing S] (T : TopCat) (σ : R →+* S)

def coefficient :
    godementConstantPlus R T ⟶ restrictPlus T σ (godementConstantPlus S T) :=
  ObjectProperty.homMk (GodementCoefficientNormalization.coefficient T σ)

def mate (hσ : σ.Flat) (n : ℤ) :=
  sourceLinearSheafHypercohomologyMate T σ hσ (.direct (coefficient T σ)) n

theorem augmentation_square (hσ : σ.Flat) (n : ℤ) :
    (ModuleCat.extendScalars σ).map (ordinaryToGodementHyperIso R T n).hom ≫ mate T σ hσ n =
      ordinaryCoefficientComparison T σ hσ n ≫ (ordinaryToGodementHyperIso S T n).hom := by
  let H := hypercohomologyComparisonFunctor T R n
  let J := hypercohomologyComparisonFunctor T S n
  let a := constantsToGodementPlus R T
  let b := constantsToGodementPlus S T
  let u : constantPlus R T ⟶ restrictPlus T σ (constantPlus S T) :=
    ObjectProperty.homMk (constantCoefficientComplex T σ)
  let v := coefficient T σ
  let e := (flatRestrictHypercohomologyIso T σ hσ (constantPlus S T) n).hom
  let e' := (flatRestrictHypercohomologyIso T σ hσ (godementConstantPlus S T) n).hom
  have h := flatRestrictHypercohomologyIso_naturality T σ hσ b n
  change H.map (restrictPlusMap T σ b) ≫ e' =
    e ≫ (ModuleCat.restrictScalars σ).map (J.map b) at h
  have hs : a ≫ v = u ≫ restrictPlusMap T σ b := by
    apply ObjectProperty.hom_ext
    exact GodementCoefficientNormalization.augmentation_square T σ
  have hm : H.map a ≫ (H.map v ≫ e') =
      (H.map u ≫ e) ≫ (ModuleCat.restrictScalars σ).map (J.map b) := by
    rw [Category.assoc, ← h, ← Category.assoc, ← Category.assoc,
      ← H.map_comp, ← H.map_comp, hs]
  unfold mate ordinaryCoefficientComparison sourceLinearSheafHypercohomologyMate
  simp only [PseudoMorphism.realize_direct]
  exact (ModuleCat.extendRestrictScalarsAdj σ).homEquiv_naturality_right_square
    (H.map a) (H.map v ≫ e') (H.map u ≫ e) (J.map b) hm

theorem isIso_iff (hσ : σ.Flat) (n : ℤ) :
    IsIso (ordinaryCoefficientComparison T σ hσ n) ↔ IsIso (mate T σ hσ n) := by
  let a := (ModuleCat.extendScalars σ).map (ordinaryToGodementHyperIso R T n).hom
  let b := (ordinaryToGodementHyperIso S T n).hom
  have h : a ≫ mate T σ hσ n = ordinaryCoefficientComparison T σ hσ n ≫ b :=
    augmentation_square T σ hσ n
  calc
    _ ↔ IsIso (ordinaryCoefficientComparison T σ hσ n ≫ b) :=
      (isIso_comp_right_iff (ordinaryCoefficientComparison T σ hσ n) b).symm
    _ ↔ IsIso (a ≫ mate T σ hσ n) := by rw [h]
    _ ↔ _ := isIso_comp_left_iff a _

end CodexAIGC.OrdinaryGodementCoefficientMate

#print axioms CodexAIGC.OrdinaryGodementCoefficientMate.augmentation_square
#print axioms CodexAIGC.OrdinaryGodementCoefficientMate.isIso_iff
