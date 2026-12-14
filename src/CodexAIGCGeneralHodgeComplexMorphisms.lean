import CodexAIGCGeneralHodgeComplexCohomology
import CodexAIGCComparisonChainMorphisms
import CodexAIGCBifilteredHomologyMaps

/-! Genuine morphism data for real-subring non-sheaf Hodge complexes.
The comparison square consists of actual componentwise morphisms of the
source-linear zigzags. No induced cohomological Hodge preservation is input.
Prepared source: not yet compiled. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open CategoryTheory Comparison
namespace NativeFilteredCochain
variable {K : Type*} [Field K] (C D : NativeFilteredCochain K)
structure Hom where
  chain : C.complex ⟶ D.complex
  preserves : ∀ n p, ((C.filtration n).step p).map (chain.f n).hom ≤
    (D.filtration n).step p
namespace Hom
variable {C D : NativeFilteredCochain K}
def toBounded (f : Hom C D) : C.toBounded ⟶ D.toBounded := f.chain
theorem cohomology_preserves (f : Hom C D) (n p : ℤ) :
    ((C.cohomologyFiltration n).step p).map
      (HomologicalComplex.homologyMap f.chain n).hom ≤
        (D.cohomologyFiltration n).step p :=
  BifilteredCochainComplex.actualHomologyMap_preserves
    (C:=C.toBifiltered) (D:=D.toBifiltered) f.chain f.preserves n p
end Hom
end NativeFilteredCochain

namespace GeneralCoefficientHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  {m : ℤ} (H G : GeneralCoefficientHodgeComplex R m)
structure Hom where
  source : H.source ⟶ G.source
  native : NativeFilteredCochain.Hom H.native G.native
  comparison : Comparison.PseudoMorphism.Hom H.comparison G.comparison
  comparison_source : comparison.source = source
  comparison_target : comparison.target =
    (restrictBoundedCochain (algebraMap R ℂ)).map native.toBounded
end GeneralCoefficientHodgeComplex
end CodexAIGC.MixedHodge