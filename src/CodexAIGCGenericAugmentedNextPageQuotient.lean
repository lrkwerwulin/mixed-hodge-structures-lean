import CodexAIGCGenericAugmentedNextPageCoherence
import CodexAIGCShortComplexScalarCycles

/-! The actual kernel/range quotient dictionary for the next-page scalar
augmentation. No page isomorphism or filtration compatibility is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S] (f : K →+* S) (hf : f.Flat)
  {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain S}
  (b : Comparison.PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict f D))

theorem augmentedNextPage_quotient_square (t : ℕ) (a n : ℤ) :
    letI := extendScalars_preservesHomology f hf
    (ModuleCat.extendScalars f).map
      (C.weighted.nextPageEquiv (t+1) a n).symm.toModuleIso.hom ≫
        augmentedSpectralPageComparison f b (t+1) a n =
    (ShortComplexScalarCycles.scalarQuotientHomologyIso f hf
      (C.weighted.pageShortComplex (t+1) a n)).hom ≫
        ShortComplex.homologyMap (augmentedSpectralShortComparison f b t a n) ≫
          (D.weighted.nextPageHomologyIso (t+1) a n).inv := by
  letI := extendScalars_preservesHomology f hf
  let E := ModuleCat.extendScalars f
  let T := C.weighted.pageShortComplex (t+1) a n
  let e := (C.weighted.nextPageEquiv (t+1) a n).toModuleIso
  have h := congrArg (fun q => E.map e.inv ≫ q)
    (homologicalNextPageAugmentation_eq f hf b t a n)
  have hs := ShortComplexScalarCycles.scalarQuotientHomologyIso_asCanonical f hf T
  change E.map e.inv ≫
    (E.map (e.hom ≫ T.moduleCatHomologyIso.inv) ≫
      (T.mapHomologyIso E).inv ≫
        ShortComplex.homologyMap (augmentedSpectralShortComparison f b t a n) ≫
          (D.weighted.nextPageHomologyIso (t+1) a n).inv) = _ at h
  have hm : E.map e.inv ≫ E.map (e.hom ≫ T.moduleCatHomologyIso.inv) =
      E.map T.moduleCatHomologyIso.inv := by
    rw [← Functor.map_comp,Iso.inv_hom_id_assoc]
  simp only [← Category.assoc] at h
  rw [hm] at h
  rw [hs]
  exact h.symm

end CodexAIGC.MixedHodge.BoundedWeightedCochain
