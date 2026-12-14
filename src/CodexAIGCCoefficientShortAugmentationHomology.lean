import CodexAIGCCoefficientShortHomologyCounit

/-! Prepared, unverified: homology of the genuine scalar augmentation of an
arbitrary short-complex map. The scalar counit is never assumed invertible. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S]

theorem coefficientShortAugmentation_homology
    (f : K →+* S) (hf : f.Flat)
    (T : ShortComplex (ModuleCat K)) (U : ShortComplex (ModuleCat S))
    (b : T ⟶ U.map (ModuleCat.restrictScalars f)) :
    letI := extendScalars_preservesHomology f hf
    ShortComplex.homologyMap
      (((ModuleCat.extendScalars f).mapShortComplex).map b ≫
        BoundedWeightedCochain.coefficientSpectralShortCounit f U) =
      (T.mapHomologyIso (ModuleCat.extendScalars f)).hom ≫
        (ModuleCat.extendScalars f).map (ShortComplex.homologyMap b) ≫
        (ModuleCat.extendScalars f).map (U.mapHomologyIso (ModuleCat.restrictScalars f)).hom ≫
        (ModuleCat.extendRestrictScalarsAdj f).counit.app U.homology := by
  letI := extendScalars_preservesHomology f hf
  have hb := ShortComplex.mapHomologyIso_hom_naturality b (ModuleCat.extendScalars f)
  have hc := coefficientShortCounit_homology f hf U
  rw [ShortComplex.homologyMap_comp,hc]
  simpa only [Category.assoc] using congrArg (fun q => q ≫
    (ModuleCat.extendScalars f).map (U.mapHomologyIso (ModuleCat.restrictScalars f)).hom ≫
      (ModuleCat.extendRestrictScalarsAdj f).counit.app U.homology) hb

end CodexAIGC.MixedHodge