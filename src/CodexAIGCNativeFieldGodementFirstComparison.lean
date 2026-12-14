import CodexAIGCNativeGodementAugmentedMateIdentification
import CodexAIGCNativeFieldSheafFirstComparison

/-! Prepared, unverified: the actual Field-R source branch has a genuine
Godement first comparison. Its augmented Hn isomorphism is derived from
finite rank-one rationalization and the canonical full-kappa mate square.
No Godement comparison isomorphism is a factory input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge
open CategoryTheory NativeModuleSheaves NativeSheafCoefficients Comparison
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  [Fact (IsField R)] {X : TopCat}

lemma NativeGeneralSheafMixedHodgeComplex.godementFirstComparison_isAugmentedPseudoIso
    (H : NativeGeneralSheafMixedHodgeComplex R X) :
    (H.firstComparison.godementSections X
      (algebraMap R (CanonicalRationalization.Carrier R))).IsAugmentedPseudoIso
      (GeneralCoefficientMixedHodgeComplexData.rationalization_algebraMap_flat R) := by
  intro n
  let f := algebraMap R (CanonicalRationalization.Carrier R)
  let hf := GeneralCoefficientMixedHodgeComplexData.rationalization_algebraMap_flat R
  let e := (ModuleCat.extendScalars f).mapIso
    (nativeGodementHypercohomologyComputedIso R X H.source n)
  let d := nativeGodementHypercohomologyComputedIso
    (CanonicalRationalization.Carrier R) X H.rationalized.toPlus n
  let p := H.firstComparison.godementSections X f
  let m := sourceLinearSheafHypercohomologyMate X f hf H.firstComparison n
  letI : IsIso m := H.firstComparison_hypercohomology_isIso n
  have hs := godementSections_augmentedCohomologyMap_square X f hf H.firstComparison n
  have he : p.augmentedCohomologyMap hf n = e.inv ≫ m ≫ d.hom := by
    have hh := congrArg (fun g => e.inv ≫ g) hs
    change e.inv ≫ (e.hom ≫ p.augmentedCohomologyMap hf n) =
      e.inv ≫ (m ≫ d.hom) at hh
    simpa only [Iso.inv_hom_id_assoc, Category.assoc] using hh
  change IsIso (p.augmentedCohomologyMap hf n)
  rw [he]
  infer_instance

end CodexAIGC.MixedHodge
