import CodexAIGCGeneralMixedCanonicalHodgeConvergence
import CodexAIGCGeneralMixedGradedCohomologyScalarEquiv
import CodexAIGCGeneralMixedPageInduction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

/-- Purity on true GrW of cohomology, with the canonical native comparison and all Hodge steps. -/
theorem gradedCohomology_pure_presentation (a n : ℤ) :
    ∃ hfinite : Module.Finite (CanonicalRationalization.Carrier R)
        ((H.rationalized.weighted.cohomologyWeight n).Graded a),
      letI := hfinite
      ∃ G : CoefficientHodgeStructure (CanonicalRationalization.Carrier R)
          ((H.rationalized.weighted.cohomologyWeight n).Graded a),
        G.IsWeight (a+n) ∧ ∀ p : ℤ,
          (G.hodge.step p).map (H.gradedCohomologyScalarEquiv a n).toLinearMap =
            (H.nativeGradedCohomologyHodge a n).step p := by
  obtain ⟨N,hN⟩ := BoundedWeightedCochain.pseudo_eventually_all_stable H.secondComparison a n
  obtain ⟨t,ht,hZ,hB,hF⟩ := H.nativeGradedCohomology_canonical_hodge_iso a n N
  obtain ⟨hC,hTail⟩ := hN (t+2) (by omega)
  have hp : H.HasPurePagePresentation (t+1) := by
    simpa using H.purePagePresentation_from_two (t+2) (by omega)
  obtain ⟨hfinite,A,hA,hFA⟩ := hp a n
  letI := hfinite
  let e := H.rationalized.weighted.pageGradedHomologyEquiv (t+2) a n hC.1 hC.2
  let hfiniteG := Module.Finite.equiv e
  refine ⟨hfiniteG,?_⟩
  letI := hfiniteG
  let G := A.transportAlong e
  refine ⟨G,A.transportAlong_isWeight e hA,?_⟩
  intro p
  have hs := H.gradedCohomology_scalar_page_square (t+1) a n hC hTail ⟨hZ,hB⟩
  rw [A.transportAlong_hodge_step e p,← Submodule.map_comp,hs]
  rw [Submodule.map_comp,hFA p]
  exact hF p

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
