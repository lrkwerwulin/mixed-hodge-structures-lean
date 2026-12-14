import CodexAIGCGenericSpectralRestriction
import CodexAIGCBoundedWeightedGradedRestriction
import CodexAIGCCoefficientRestrictionComplexCohomology
import CodexAIGCGenericHomologyComparison

/-! Prepared, unverified restricted E1/GrW homology carrier coherence.
The actual page quotient dictionary equals the actual graded-complex
restriction dictionary followed by canonical Hn restriction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
variable {K S : Type} [Field K] [Field S] (f : K →+* S)
  (D : BoundedWeightedCochain S)

private def cohomologyWeight (C : CochainComplex (ModuleCat K) ℤ) : WeightedCochainComplex K where
  complex := C
  weight _ := IncreasingFiltration.concentrated 0
  weight_preserves := by
    intro i j a
    by_cases h : a < 0 <;> simp [IncreasingFiltration.concentrated,h]

private def cohomologyWeightMap {C E : CochainComplex (ModuleCat K) ℤ} (g : C ⟶ E) :
    WeightedCochainComplex.Map (cohomologyWeight C) (cohomologyWeight E) where
  chainMap := g
  weight_preserves := by
    intro i a
    by_cases h : a < 0 <;> simp [cohomologyWeight,IncreasingFiltration.concentrated,h]

theorem restrictedEOneHomology (a n : ℤ) :
    ModuleCat.ofHom (restrictedPageEquiv f D 1 a n).toLinearMap ≫
      (ModuleCat.restrictScalars f).map (D.weighted.eOneComplexHomologyIso a n).hom =
    ((restrict f D).weighted.eOneComplexHomologyIso a n).hom ≫
      HomologicalComplex.homologyMap (restrictedGradedComplexIso f D a).hom n ≫
      (mappedCohomologyIso (ModuleCat.restrictScalars f) (D.graded a).complex n).hom := by
  let g := cohomologyWeightMap (restrictedGradedComplexIso f D a).hom
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace ((restrict f D).weighted.spectralCycles 1 a n)
    ((restrict f D).weighted.spectralBoundaries 1 a n)).mkQ_surjective x
  let z := (restrict f D).weighted.cyclesOneToGradedCycles a n v
  let xR := g.cochainCyclesLinear n z
  let zS := D.weighted.cyclesOneToGradedCycles a n
    ⟨v.val,v.property⟩
  have hx : CoefficientRestrictionCohomology.shortCyclesEquiv f
      ((D.graded a).complex.sc' (n-1) n (n+1)) xR=zS := by
    apply Subtype.ext
    exact CoefficientRestrictionCohomology.shortCyclesEquiv_value f
      ((D.graded a).complex.sc' (n-1) n (n+1)) xR
  have hp := congrArg (fun q => q.hom xR)
    (CoefficientRestrictionCohomology.cohomologyProjection_square f (D.graded a).complex n)
  change _ = (CoefficientRestrictionCohomology.cohomologyProjection
    (D.graded a).complex n).hom
      (CoefficientRestrictionCohomology.shortCyclesEquiv f
        ((D.graded a).complex.sc' (n-1) n (n+1)) xR) at hp
  rw [hx] at hp
  have hm := LinearMap.congr_fun (g.cohomologyLinear_projection n) z
  rw [g.cohomologyLinear_eq_homologyMap n] at hm
  exact hp.symm.trans (congrArg
    (mappedCohomologyIso (ModuleCat.restrictScalars f) (D.graded a).complex n).hom hm.symm)
end CodexAIGC.MixedHodge.BoundedWeightedCochain
