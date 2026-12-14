import CodexAIGCNativeGodementRawHypercohomologyMate

/-! Actual: the genuine whole-kappa Godement augmentation
on cohomology is exactly the canonical sheaf hypercohomology scalar mate.
This identifies maps, without declaring either map invertible. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory NativeModuleSheaves Comparison
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

lemma godementSections_augmentedCohomologyMap_square (hf : f.Flat)
    {C : CochainComplex.Plus (ModuleSheaf R X)}
    {D : CochainComplex.Plus (ModuleSheaf S X)}
    (p : SourceLinearSheafComparison X f C D) (n : ℤ) :
    (ModuleCat.extendScalars f).map
        (nativeGodementHypercohomologyComputedIso R X C n).hom ≫
      (p.godementSections X f).augmentedCohomologyMap hf n =
    sourceLinearSheafHypercohomologyMate X f hf p n ≫
      (nativeGodementHypercohomologyComputedIso S X D n).hom := by
  let F := ModuleCat.extendScalars f
  let U := ModuleCat.restrictScalars f
  let adj := ModuleCat.extendRestrictScalarsAdj f
  let eC := nativeGodementHypercohomologyComputedIso R X C n
  let eD := nativeGodementHypercohomologyComputedIso S X D n
  let q := p.godementSections X f
  let v := BoundedCochain.comparisonCohomologyMap (ModuleCat R) q n ≫
    (mappedCohomologyIso U ((nativeGodementSectionsBoundedFunctor S X).obj D).complex n).hom
  let u := p.realize (hypercohomologyComparisonFunctor X R n)
    (hypercohomologyComparisonFunctor_inverts X R n) ≫
    (flatRestrictHypercohomologyIso X f hf D n).hom
  have hs : eC.hom ≫ v = u ≫ U.map eD.hom :=
    godementRawComparison_restriction_square X f hf p n
  have ha := q.augmentedCohomologyMap_eq_moduleCounit hf n
  have hc := adj.counit.naturality eD.hom
  have h1 := congrArg (fun g => F.map g ≫ adj.counit.app
    (((nativeGodementSectionsBoundedFunctor S X).obj D).complex.homology n)) hs
  simp only [CategoryTheory.Functor.map_comp, Category.assoc] at h1
  rw [ha]
  change F.map eC.hom ≫ F.map v ≫ adj.counit.app
    (((nativeGodementSectionsBoundedFunctor S X).obj D).complex.homology n) = _
  change F.map eC.hom ≫ F.map v ≫ adj.counit.app
    (((nativeGodementSectionsBoundedFunctor S X).obj D).complex.homology n) =
    ((adj.homEquiv _ _).symm u) ≫ eD.hom
  rw [Adjunction.homEquiv_counit]
  have h2 := congrArg (fun g => F.map u ≫ g) hc
  simp only [CategoryTheory.Functor.comp_map] at h2
  exact h1.trans h2

end CodexAIGC.MixedHodge.NativeSheafCoefficients
