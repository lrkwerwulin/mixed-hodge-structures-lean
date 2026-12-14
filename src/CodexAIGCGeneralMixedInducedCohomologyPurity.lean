import CodexAIGCGeneralMixedCohomologyGradedHodge
import CodexAIGCGeneralMixedGradedCohomologyPurity
import CodexAIGCCoefficientPureCriterion

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
private theorem filtration_eq_of_steps {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    (F G : DecreasingFiltration L V) (h : ∀ p, F.step p = G.step p) : F = G := by
  cases F with
  | mk f hf hb =>
    cases G with
    | mk g hg gb =>
      have he : f = g := funext h
      cases he
      rfl

variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem rationalizedCohomology_induced_pure (a n : ℤ) :
    ∃ hfinite : Module.Finite (CanonicalRationalization.Carrier R)
        ((H.rationalized.weighted.cohomologyWeight n).Graded a),
      letI := hfinite
      IsRealPure (a+n) (inducedRealFieldGradedHodge
        (H.rationalized.weighted.cohomologyWeight n) (H.rationalizedCohomologyHodge n) a) := by
  obtain ⟨hfinite,G,hG,hF⟩ := H.gradedCohomology_pure_presentation a n
  refine ⟨hfinite,?_⟩
  letI := hfinite
  have heq : inducedFieldGradedHodge (H.rationalized.weighted.cohomologyWeight n)
      (H.rationalizedCohomologyHodge n) a = G.hodge := by
    apply filtration_eq_of_steps
    intro p
    apply Submodule.map_injective_of_injective (H.gradedCohomologyScalarEquiv a n).injective
    exact (H.gradedCohomologyScalarEquiv_hodge a n p).trans (hF p).symm
  have hr : inducedRealFieldGradedHodge (H.rationalized.weighted.cohomologyWeight n)
      (H.rationalizedCohomologyHodge n) a = G.realHodge.hodge := by
    apply filtration_eq_of_steps
    intro p
    ext x
    change CoefficientRealification.complexEquiv x ∈
      (inducedFieldGradedHodge (H.rationalized.weighted.cohomologyWeight n)
        (H.rationalizedCohomologyHodge n) a).step p ↔ x ∈ G.realHodge.hodge.step p
    rw [heq]
    change CoefficientRealification.complexEquiv.symm
      (CoefficientRealification.complexEquiv x) ∈ G.realHodge.hodge.step p ↔ _
    rw [LinearEquiv.symm_apply_apply]
  rw [hr]
  intro p
  simpa only [RealHodgeStructure.toPure_hodge_step] using
    (G.realHodge.toPure (a+n) hG).opposed p

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
