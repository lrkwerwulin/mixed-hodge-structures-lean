import CodexAIGCGenericSpectralComparison
import CodexAIGCGenericGradedSurjectivity
import CodexAIGCGenericEOneComparisonDifferential

/-! Prepared, unverified actual filtered-to-unfiltered quasi-isomorphism
criterion. It is derived from E1, true spectral comparison and finite
cohomology weights; no FD term or total quasi-isomorphism input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
variable {K : Type} [Field K] {C D : BoundedWeightedCochain K}

/-- Every genuine GrW quasi-isomorphism becomes an ordinary quasi-isomorphism. -/
theorem unfiltered_quasiIso_of_filtered (f : C ⟶ D)
    (hf : filteredQuasiIso f) : QuasiIso f.chainMap := by
  have hE1 : ∀ a n : ℤ, Function.Bijective (f.spectralMap 1 a n) := by
    intro a n
    letI := filteredQuasiIso_inverted_eOne a n f hf
    exact (asIso ((eOneFunctor a n).map f)).toLinearEquiv.bijective
  apply (quasiIso_iff f.chainMap).mpr
  intro n
  apply (quasiIsoAt_iff_isIso_homologyMap f.chainMap n).mpr
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hb : Function.Bijective (f.cohomologyLinear n) := by
    constructor
    · exact injective_of_filteredGradedMap_injective
        (C.weighted.cohomologyWeight n) (D.weighted.cohomologyWeight n)
        (f.cohomologyLinear n) (f.cohomologyLinear_preserves_weight n)
        (fun a => (f.cohomologyGradedMap_bijective_of_eOne hE1 a n).1)
    · exact surjective_of_filteredGradedMap_surjective
        (C.weighted.cohomologyWeight n) (D.weighted.cohomologyWeight n)
        (f.cohomologyLinear n) (f.cohomologyLinear_preserves_weight n)
        (fun a => (f.cohomologyGradedMap_bijective_of_eOne hE1 a n).2)
  rw [f.cohomologyLinear_eq_homologyMap n] at hb
  exact hb
end CodexAIGC.MixedHodge.BoundedWeightedCochain
