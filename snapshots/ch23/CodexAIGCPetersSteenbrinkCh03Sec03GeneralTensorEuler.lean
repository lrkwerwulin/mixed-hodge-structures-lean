import CodexAIGCCoefficientPureGrothendieckRing
import CodexAIGCPetersSteenbrinkCh03Sec03ShortExact
import CodexAIGCPetersSteenbrinkCh03Sec03OrdinaryTensor

noncomputable section

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03

/-- Formula (III–12) for the ordinary coefficient tensor, with finite
original-coefficient cohomology and finite support of both Euler sums. -/
theorem lemma_3_20_2_tensorEuler {R : Subring ℝ} [IsNoetherianRing R]
    [CanonicalRationalization.HasField R]
    (A B : GeneralCoefficientMixedHodgeComplex R)
    (finite : ∀ n : ℤ, Module.Finite R ((OrdinaryTensor.total A.source B.source).complex.homology n))
    (S T : Finset (ℤ × ℤ)) (hA : SupportsWeightCohomology A S) (hB : SupportsWeightCohomology B T) :
    let C := OrdinaryTensor.lemma_3_20_2_tensor A B finite
    ∃ U : Finset (ℤ × ℤ), SupportsWeightCohomology C U ∧
      gradedHodgeEuler R C U = gradedHodgeEuler R A S * gradedHodgeEuler R B T := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03
