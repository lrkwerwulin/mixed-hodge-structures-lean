import CodexAIGCGenericWeightedQuasiIsoDetection
import CodexAIGCGenericGradedInjectiveStrictness

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
variable {K : Type} [Field K] {C D : BoundedWeightedCochain K}

theorem filteredQuasiIso_cohomology_bijective_strict (g : C ⟶ D)
    (hg : filteredQuasiIso g) (n : ℤ) :
    Function.Bijective (g.cohomologyLinear n) ∧
      ∀ a : ℤ, ((C.weighted.cohomologyWeight n).step a).map (g.cohomologyLinear n) =
        (D.weighted.cohomologyWeight n).step a := by
  letI : QuasiIso g.chainMap := unfiltered_quasiIso_of_filtered g hg
  have hb : Function.Bijective (g.cohomologyLinear n) := by
    rw [g.cohomologyLinear_eq_homologyMap n]
    exact (asIso (HomologicalComplex.homologyMap g.chainMap n)).toLinearEquiv.bijective
  refine ⟨hb,?_⟩
  intro a
  have hE1 : ∀ b m : ℤ,Function.Bijective (g.spectralMap 1 b m) := by
    intro b m
    letI := filteredQuasiIso_inverted_eOne b m g hg
    exact (asIso ((eOneFunctor b m).map g)).toLinearEquiv.bijective
  have hs := strict_step_of_filteredGradedMap_injective
    (C.weighted.cohomologyWeight n) (D.weighted.cohomologyWeight n)
    (g.cohomologyLinear n) (g.cohomologyLinear_preserves_weight n)
    (fun b => (g.cohomologyGradedMap_bijective_of_eOne hE1 b n).1) a
  rw [LinearMap.range_eq_top.mpr hb.2,top_inf_eq] at hs
  exact hs

end CodexAIGC.MixedHodge.BoundedWeightedCochain