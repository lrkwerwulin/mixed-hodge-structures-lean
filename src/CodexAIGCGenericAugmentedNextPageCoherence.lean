import CodexAIGCGenericAugmentedNextPage
import CodexAIGCGenericRestrictedNextPageHomology

/-! Prepared and unverified: full raw κ next-page coherence, including the
actual scalar counit. No total augmentation or page comparison is assumed
invertible. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S] (f : K →+* S) (hf : f.Flat)
  {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain S}
  (b : Comparison.PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict f D))

theorem restrictedSpectralNextPage_homology_square (t : ℕ) (a n : ℤ) :
    (C.weighted.nextPageHomologyIso (t+1) a n).hom ≫
      ShortComplex.homologyMap (restrictedSpectralShortComparison f b t a n) ≫
        ((D.weighted.pageShortComplex (t+1) a n).mapHomologyIso
          (ModuleCat.restrictScalars f)).hom =
    restrictedSpectralPageComparison f b (t+1) a n ≫
      (ModuleCat.restrictScalars f).map (D.weighted.nextPageHomologyIso (t+1) a n).hom := by
  have hκ := realized_nextPageHomologyMap_square b t a n
  have hR := restrictedNextPageHomology_square f D (t+1) a n
  unfold restrictedSpectralShortComparison restrictedSpectralPageComparison
  rw [ShortComplex.homologyMap_comp]
  simp only [Category.assoc]
  rw [← Category.assoc _ (ShortComplex.homologyMap
    (b.realize (spectralPageShortFunctor (t+1) a n)
      (filteredQuasiIso_inverted_spectralPageShort t a n))) _,hκ]
  simpa only [Category.assoc] using congrArg (fun q =>
    b.realize (spectralPageFunctor ((t+1)+1) a n)
      (filteredQuasiIso_inverted_spectralPage (t+1) a n) ≫ q) hR

theorem homologicalNextPageAugmentation_eq (t : ℕ) (a n : ℤ) :
    letI := extendScalars_preservesHomology f hf
    homologicalNextPageAugmentation f hf b t a n =
      augmentedSpectralPageComparison f b (t+1) a n := by
  letI := extendScalars_preservesHomology f hf
  let E := ModuleCat.extendScalars f
  let R := ModuleCat.restrictScalars f
  let T := C.weighted.pageShortComplex (t+1) a n
  let U := D.weighted.pageShortComplex (t+1) a n
  let ec := C.weighted.nextPageHomologyIso (t+1) a n
  let ed := D.weighted.nextPageHomologyIso (t+1) a n
  have hAug := coefficientShortAugmentation_homology f hf T U
    (restrictedSpectralShortComparison f b t a n)
  have hRaw := congrArg (fun q => E.map q)
    (restrictedSpectralNextPage_homology_square f b t a n)
  simp only [Functor.map_comp] at hRaw
  have hε := (ModuleCat.extendRestrictScalarsAdj f).counit.naturality ed.hom
  change ShortComplex.homologyMap (augmentedSpectralShortComparison f b t a n) =
    (T.mapHomologyIso E).hom ≫
      E.map (ShortComplex.homologyMap (restrictedSpectralShortComparison f b t a n)) ≫
      E.map (U.mapHomologyIso R).hom ≫
      (ModuleCat.extendRestrictScalarsAdj f).counit.app U.homology at hAug
  have h₁ := congrArg (fun q => E.map ec.hom ≫ (T.mapHomologyIso E).inv ≫ q ≫ ed.inv) hAug
  simp only [Category.assoc,Iso.inv_hom_id_assoc] at h₁
  have hRaw' := congrArg (fun q => q ≫
    (ModuleCat.extendRestrictScalarsAdj f).counit.app U.homology ≫ ed.inv) hRaw
  simp only [Category.assoc] at hRaw'
  change E.map (R.map ed.hom) ≫
    (ModuleCat.extendRestrictScalarsAdj f).counit.app U.homology =
    (ModuleCat.extendRestrictScalarsAdj f).counit.app (ModuleCat.of S (D.weighted.SpectralPage ((t+1)+1) a n)) ≫ ed.hom at hε
  have h₃ := congrArg (fun q =>
    E.map (restrictedSpectralPageComparison f b (t+1) a n) ≫ q ≫ ed.inv) hε
  simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id] at h₃
  exact h₁.trans (hRaw'.trans h₃)

end CodexAIGC.MixedHodge.BoundedWeightedCochain