import CodexAIGCGeneralCoefficientMixedHodgeComplex
import CodexAIGCComparisonDiagramComposition

/-! Genuine raw mixed-Hodge-complex morphism data with both κ diagrams.
No cohomological Hodge/mixed-Hodge preservation is an input.
Prepared source: not yet compiled. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open CategoryTheory Comparison
namespace BoundedNativeBifilteredCochain
structure Hom (C D : BoundedNativeBifilteredCochain) where
  chain : C.bifiltered.complex ⟶ D.bifiltered.complex
  weight_preserves : ∀ i a,
    ((C.bifiltered.weight i).step a).map (chain.f i).hom ≤ (D.bifiltered.weight i).step a
  filtration_preserves : ∀ i p,
    ((C.bifiltered.filtration i).step p).map (chain.f i).hom ≤ (D.bifiltered.filtration i).step p
namespace Hom
variable {C D : BoundedNativeBifilteredCochain}
def toWeighted (f : Hom C D) : C.toWeighted ⟶ D.toWeighted where
  chainMap := f.chain
  weight_preserves := f.weight_preserves
end Hom
end BoundedNativeBifilteredCochain
namespace GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H G : GeneralCoefficientMixedHodgeComplex R)
structure Hom where
  source : H.source ⟶ G.source
  rationalized : H.rationalized ⟶ G.rationalized
  native : BoundedNativeBifilteredCochain.Hom H.native G.native
  firstComparison : Comparison.PseudoMorphism.Hom H.firstComparison G.firstComparison
  first_source : firstComparison.source = source
  first_target : firstComparison.target =
    (restrictBoundedCochain (algebraMap R (CanonicalRationalization.Carrier R))).map
      (BoundedWeightedCochain.forget.map rationalized)
  secondComparison : Comparison.PseudoMorphism.Hom H.secondComparison G.secondComparison
  second_source : secondComparison.source = rationalized
  second_target : secondComparison.target =
    (BoundedWeightedCochain.restrictFunctor
      (algebraMap (CanonicalRationalization.Carrier R) ℂ)).map native.toWeighted
end GeneralCoefficientMixedHodgeComplex
end CodexAIGC.MixedHodge