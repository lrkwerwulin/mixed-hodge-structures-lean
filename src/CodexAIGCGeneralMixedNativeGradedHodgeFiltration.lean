import CodexAIGCGeneralMixedEventualHodgeConvergence

noncomputable section
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

def nativeGradedCohomologyHodge (a n : ℤ) :
    DecreasingFiltration ℂ ((H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).Graded a) :=
  ((H.native.bifiltered.cohomologyFiltration n).restrict
    ((H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step a)).map
      (gradedClass ((H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step a)
        ((H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step (a-1)))
      (relativeSubspace _ _).mkQ_surjective

theorem nativeGradedCohomologyHodge_step (a n p : ℤ) :
    (H.nativeGradedCohomologyHodge a n).step p =
      H.nativeGradedCohomologyHodgeStep a n p := by
  change (((H.native.bifiltered.cohomologyFiltration n).step p).comap _).map _ = _
  unfold nativeGradedCohomologyHodgeStep
  apply congrArg (fun P : Submodule ℂ ((H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step a) => P.map (gradedClass
    ((H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step a)
    ((H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step (a-1))))
  ext x
  simp only [Submodule.mem_comap,Submodule.mem_inf]
  exact ⟨fun hx => ⟨hx,x.property⟩,fun hx => hx.1⟩

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex