import CodexAIGCModuleShortHomologyClasses
import CodexAIGCCoefficientRestrictionCohomology
import CodexAIGCGenericSpectralHomologyComparison
import CodexAIGCGenericSpectralRestrictionShortComplex

/-! Prepared and unverified. The canonical restriction comparison at the
next page is constructed through the actual short-complex homology. Its
isomorphism follows from the genuine restriction short-complex isomorphism.
The equality with the representative-defined restrictedPageMap remains a
separate dictionary theorem, and is not included as an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S] (f : K →+* S)
  (D : BoundedWeightedCochain S)

def restrictedNextPageHomologyHom (r : ℕ) (a n : ℤ) :
    ModuleCat.of K ((restrict f D).weighted.SpectralPage (r+1) a n) ⟶
      (ModuleCat.restrictScalars f).obj
        (ModuleCat.of S (D.weighted.SpectralPage (r+1) a n)) :=
  ((restrict f D).weighted.nextPageHomologyIso r a n).hom ≫
    ShortComplex.homologyMap (restrictedSpectralShortHom f D r a n) ≫
      ((D.weighted.pageShortComplex r a n).mapHomologyIso
        (ModuleCat.restrictScalars f)).hom ≫
          (ModuleCat.restrictScalars f).map
            (D.weighted.nextPageHomologyIso r a n).inv

theorem restrictedNextPageHomologyHom_isIso (r : ℕ) (a n : ℤ) :
    IsIso (restrictedNextPageHomologyHom f D r a n) := by
  letI := restrictedSpectralShortHom_isIso f D r a n
  unfold restrictedNextPageHomologyHom
  infer_instance


theorem restrictedNextPageHomologyHom_eq (r : ℕ) (a n : ℤ) :
    restrictedNextPageHomologyHom f D r a n =
      restrictedSpectralPageHom f D (r+1) a n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace
    ((restrict f D).weighted.spectralCycles (r+1) a n)
    ((restrict f D).weighted.spectralBoundaries (r+1) a n)).mkQ_surjective x
  let T := D.weighted.pageShortComplex r a n
  let c := (restrict f D).weighted.nextCyclesToPageCycles r a n v
  let g := restrictedSpectralShortHom f D r a n
  let y := ModuleShortHomologyClasses.cyclesLinear g c
  have hy : CoefficientRestrictionCohomology.shortCyclesEquiv f T y =
      D.weighted.nextCyclesToPageCycles r a n ⟨v.val,v.property⟩ := by
    apply Subtype.ext
    calc
      _ = y.val := CoefficientRestrictionCohomology.shortCyclesEquiv_value f T y
      _ = _ := rfl
  have h₁ := congrArg (fun q => q.hom c)
    (ModuleShortHomologyClasses.projection_homologyMap g)
  have h₂ := congrArg (fun q => q.hom y)
    (CoefficientRestrictionCohomology.shortCohomology_projection f T)
  change (T.mapHomologyIso (ModuleCat.restrictScalars f)).hom.hom
    ((T.map (ModuleCat.restrictScalars f)).moduleCatHomologyIso.inv.hom
      ((T.map (ModuleCat.restrictScalars f)).moduleCatLeftHomologyData.π.hom y)) =
    T.moduleCatHomologyIso.inv.hom (T.moduleCatLeftHomologyData.π.hom
      (CoefficientRestrictionCohomology.shortCyclesEquiv f T y)) at h₂
  rw [hy] at h₂
  have h₁' := congrArg (fun z =>
    ((T.mapHomologyIso (ModuleCat.restrictScalars f)).hom ≫
      (ModuleCat.restrictScalars f).map (D.weighted.nextPageHomologyIso r a n).inv).hom z) h₁
  have h₂' := congrArg (fun z =>
    ((ModuleCat.restrictScalars f).map (D.weighted.nextPageHomologyIso r a n).inv).hom z) h₂
  have hcancel := congrArg (fun q => q.hom
    (gradedClass (D.weighted.spectralCycles (r+1) a n)
      (D.weighted.spectralBoundaries (r+1) a n) ⟨v.val,v.property⟩))
    (D.weighted.nextPageHomologyIso r a n).hom_inv_id
  exact h₁'.trans (h₂'.trans hcancel)

theorem restrictedNextPageHomology_square (r : ℕ) (a n : ℤ) :
    ((restrict f D).weighted.nextPageHomologyIso r a n).hom ≫
      ShortComplex.homologyMap (restrictedSpectralShortHom f D r a n) ≫
        ((D.weighted.pageShortComplex r a n).mapHomologyIso
          (ModuleCat.restrictScalars f)).hom =
    restrictedSpectralPageHom f D (r+1) a n ≫
      (ModuleCat.restrictScalars f).map (D.weighted.nextPageHomologyIso r a n).hom := by
  have h := restrictedNextPageHomologyHom_eq f D r a n
  change ((restrict f D).weighted.nextPageHomologyIso r a n).hom ≫
    ShortComplex.homologyMap (restrictedSpectralShortHom f D r a n) ≫
      ((D.weighted.pageShortComplex r a n).mapHomologyIso
        (ModuleCat.restrictScalars f)).hom ≫
          (ModuleCat.restrictScalars f).map (D.weighted.nextPageHomologyIso r a n).inv =
    restrictedSpectralPageHom f D (r+1) a n at h
  have h' := congrArg (fun q => q ≫ (ModuleCat.restrictScalars f).map
    (D.weighted.nextPageHomologyIso r a n).hom) h
  simp only [Category.assoc,← Functor.map_comp,Iso.inv_hom_id] at h'
  exact h'
end CodexAIGC.MixedHodge.BoundedWeightedCochain