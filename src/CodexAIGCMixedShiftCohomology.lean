import CodexAIGCWeightedDegreeMaps
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory Complexification HomologicalComplex
namespace NormalizedRationalMixedHodgeComplex

/-- The actual signed short-complex shift comparison preserves normalized W and F. -/
def mixedShiftCohomologyMorphism (H : NormalizedRationalMixedHodgeComplex.{u}) (n : ℤ) :
    MixedHodgeMorphism (H.mixedShiftOne.cohomologyMixed n) (H.cohomologyMixed (n+1)) where
  linear := (H.filtered.hodgeOnly.shiftOneDegreeIso n).cohomologyEquiv.toLinearMap
  weight_preserves := by
    intro k
    let e := H.filtered.hodgeOnly.shiftOneDegreeIso n
    rw [e.cohomologyEquiv_hom]
    apply FilteredRationalCochainComplex.degreeMap_cohomology_preserves_weight
      (C := H.filtered.mixedShiftOne) (D := H.filtered) e.hom (k-n) (k-(n+1))
    have hi : e.hom.shortMap.τ₂ = 𝟙 (H.filtered.complex.X (n+1)) := by
      simp [e,HodgeFilteredRationalCochainComplex.shiftOneDegreeIso,
        HodgeFilteredRationalCochainComplex.DegreeIso.hom,
        CochainComplex.shiftShortComplexFunctor',CochainComplex.shiftEval,
        FilteredRationalCochainComplex.hodgeOnly]
    erw [hi,ModuleCat.hom_id,Submodule.map_id]
    change (H.filtered.weight (n+1)).step (k-n-1) ≤
      (H.filtered.weight (n+1)).step (k-(n+1))
    have h : k-n-1=k-(n+1) := by omega
    rw [h]
  hodge_preserves := by
    intro p
    rw [HodgeFilteredRationalCochainComplex.DegreeIso.cohomologyEquiv_hom]
    exact (H.filtered.hodgeOnly.shiftOneDegreeIso n).hom.cohomologyLinear_preserves_hodge p

/-- The inverse is derived from actual MHS strictness, rather than assumed. -/
def mixedShiftCohomologyInverse (H : NormalizedRationalMixedHodgeComplex.{u}) (n : ℤ) :
    MixedHodgeMorphism (H.cohomologyMixed (n+1)) (H.mixedShiftOne.cohomologyMixed n) :=
  (H.mixedShiftCohomologyMorphism n).inverse
    (H.filtered.hodgeOnly.shiftOneDegreeIso n).cohomologyEquiv.bijective

@[simp] theorem mixedShiftCohomologyInverse_comp (H : NormalizedRationalMixedHodgeComplex.{u}) (n : ℤ) :
    MixedHodgeMorphism.comp (H.mixedShiftCohomologyInverse n) (H.mixedShiftCohomologyMorphism n) =
      MixedHodgeMorphism.id (H.mixedShiftOne.cohomologyMixed n) :=
  MixedHodgeMorphism.inverse_comp _ _

@[simp] theorem mixedShiftCohomologyMorphism_comp (H : NormalizedRationalMixedHodgeComplex.{u}) (n : ℤ) :
    MixedHodgeMorphism.comp (H.mixedShiftCohomologyMorphism n) (H.mixedShiftCohomologyInverse n) =
      MixedHodgeMorphism.id (H.cohomologyMixed (n+1)) :=
  MixedHodgeMorphism.comp_inverse _ _

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge

