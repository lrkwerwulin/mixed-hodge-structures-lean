import CodexAIGCCanonicalShiftComparison
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory HomologicalComplex
namespace NormalizedRationalMixedHodgeComplex

/-- The genuine MHS connection has precisely mathlib's actual snake-lemma linear map. -/
theorem mixedConeSplitCohomologyConnecting_eq_snake (H J : NormalizedRationalMixedHodgeComplex.{u})
    (f : FilteredRationalCochainComplex.Map H.filtered J.filtered) (n : ℤ) :
    (H.mixedConeSplitCohomologyConnecting J f n).linear =
      (FilteredRationalCochainComplex.mixedConeConnecting f n).hom := by
  change (J.filtered.hodgeOnly.shiftOneDegreeIso n).cohomologyEquiv.toLinearMap.comp
    ((FilteredRationalCochainComplex.mixedConeConnectingFilteredMap f).cohomologyLinear n) = _
  rw [FilteredRationalCochainComplex.Map.cohomologyLinear_eq_homologyMap,
    HodgeFilteredRationalCochainComplex.shiftOneDegreeIso_eq_canonical]
  exact congrArg ModuleCat.Hom.hom
    (splitConnecting_homology (FilteredRationalCochainComplex.mixedConeShortComplex f)
      (FilteredRationalCochainComplex.mixedConeShortExact f)
      (CochainComplex.mappingCone.triangleRotateShortComplexSplitting f.chainMap) n).symm

/-- The actual snake-lemma connection, now furnished with its derived MHS preservation. -/
def mixedConeCohomologyConnecting (H J : NormalizedRationalMixedHodgeComplex.{u})
    (f : FilteredRationalCochainComplex.Map H.filtered J.filtered) (n : ℤ) :
    MixedHodgeMorphism (H.mixedShiftOne.cohomologyMixed n) (J.cohomologyMixed (n+1)) :=
  H.mixedConeSplitCohomologyConnecting J f n

@[simp] theorem mixedConeCohomologyConnecting_linear (H J : NormalizedRationalMixedHodgeComplex.{u})
    (f : FilteredRationalCochainComplex.Map H.filtered J.filtered) (n : ℤ) :
    (H.mixedConeCohomologyConnecting J f n).linear =
      (FilteredRationalCochainComplex.mixedConeConnecting f n).hom :=
  H.mixedConeSplitCohomologyConnecting_eq_snake J f n

/-- Exactness at target cohomology in the genuine cone MHS long exact sequence. -/
theorem mixedConeCohomology_exact_left (H J : NormalizedRationalMixedHodgeComplex.{u})
    (f : FilteredRationalCochainComplex.Map H.filtered J.filtered) (n : ℤ) :
    LinearMap.range (H.mixedConeCohomologyConnecting J f n).linear =
      LinearMap.ker (H.mixedConeCohomologyInclusion J f (n+1)).linear := by
  rw [mixedConeCohomologyConnecting_linear]
  change LinearMap.range _ = LinearMap.ker
    ((FilteredRationalCochainComplex.mixedConeInclusion f).cohomologyLinear (n+1))
  rw [FilteredRationalCochainComplex.Map.cohomologyLinear_eq_homologyMap]
  exact (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
    (FilteredRationalCochainComplex.mixedConeHomology_exact_left f n)

/-- Exactness at shifted source cohomology, with the actual snake connection. -/
theorem mixedConeCohomology_exact_right (H J : NormalizedRationalMixedHodgeComplex.{u})
    (f : FilteredRationalCochainComplex.Map H.filtered J.filtered) (n : ℤ) :
    LinearMap.range (H.mixedConeCohomologyProjection J f n).linear =
      LinearMap.ker (H.mixedConeCohomologyConnecting J f n).linear := by
  rw [mixedConeCohomologyConnecting_linear]
  change LinearMap.range ((FilteredRationalCochainComplex.mixedConeProjection f).cohomologyLinear n) = _
  rw [FilteredRationalCochainComplex.Map.cohomologyLinear_eq_homologyMap]
  exact (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
    (FilteredRationalCochainComplex.mixedConeHomology_exact_right f n)

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge
