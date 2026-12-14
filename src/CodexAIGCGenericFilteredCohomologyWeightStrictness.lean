import CodexAIGCGenericGradedInjectiveStrictness
import CodexAIGCGenericStableMaps
import CodexAIGCGenericSpectralFiltrations

/-! Prepared and unverified: strictness in W of the actual cohomology
map from an F subcomplex, derived from the genuine spectral-page criterion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
variable {K : Type*} [Field K] (C : BifilteredCochainComplex K)

theorem filtrationCohomology_injective_and_weight_strict
    (hstrict : ∀ r : ℕ,C.PageDifferentialStrict r) (p n : ℤ) :
    Function.Injective ((C.filtrationWeightedInclusion p).cohomologyLinear n) ∧
      ∀ a : ℤ,
        (((C.filtrationWeightedSubcomplex p).cohomologyWeight n).step a).map
          ((C.filtrationWeightedInclusion p).cohomologyLinear n) =
        LinearMap.range ((C.filtrationWeightedInclusion p).cohomologyLinear n) ⊓
          ((C.toWeightedCochainComplex.cohomologyWeight n).step a) := by
  let f := C.filtrationWeightedInclusion p
  have hpages : ∀ r a m,Function.Injective (f.spectralMap r a m) := by
    intro r a m
    exact (C.subcomplexPage_injective_and_range_inductive_of_differential_strict p r
      (fun s _ => hstrict s) a m).1
  refine ⟨f.cohomologyLinear_injective_of_pages hpages n,?_⟩
  intro a
  apply strict_step_of_filteredGradedMap_injective
    ((C.filtrationWeightedSubcomplex p).cohomologyWeight n)
    (C.toWeightedCochainComplex.cohomologyWeight n)
    (f.cohomologyLinear n) (f.cohomologyLinear_preserves_weight n)
  intro b
  exact injective_right_of_equiv_square
    ((C.filtrationWeightedSubcomplex p).stablePageGradedHomologyEquiv b n)
    (C.toWeightedCochainComplex.stablePageGradedHomologyEquiv b n) _ _
    (f.stablePageGradedHomologyEquiv_natural b n)
    (f.stablePageMap_injective_of_pages hpages b n)

end CodexAIGC.MixedHodge.BifilteredCochainComplex
