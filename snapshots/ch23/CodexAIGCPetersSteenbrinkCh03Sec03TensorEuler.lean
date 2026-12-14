import CodexAIGCNormalizedMixedTensor
import CodexAIGCNormalizedHodgeEuler
import CodexAIGCMixedGrothendieckRingLaws
import CodexAIGCPetersSteenbrinkCh03Sec03GeneralTensorEuler

/-! Formula (III–12) for the actual tensor of rational mixed Hodge
complexes in the identity-comparison model. -/

noncomputable section

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03

/-- The tensor Euler class exists and has the stipulated value in the
Grothendieck ring of rational mixed Hodge structures. Finite input
support is needed for the two factors of the product. -/
theorem lemma_3_20_2_tensorEuler_rational
    (H J : NormalizedRationalMixedHodgeComplex.{0})
    (N M : ℤ) [H.filtered.complex.IsStrictlyGE N] [J.filtered.complex.IsStrictlyGE M]
    (h : H.FiniteCohomologySupport) (j : J.FiniteCohomologySupport) :
    ∃ t : (H.tensor J N M).FiniteCohomologySupport,
      (H.tensor J N M).cohomologyEulerClass t =
        H.cohomologyEulerClass h * J.cohomologyEulerClass j := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03
