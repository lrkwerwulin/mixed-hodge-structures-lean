import CodexAIGCSmallContinuousSingularRelativeLocalNilpotence
import CodexAIGCSmallContinuousSingularShortExact
import CodexAIGCRelativeAcyclicQuasiIso

/-! Actual cover-small continuous singular chains compute the full native
continuous singular homology. The only additional hypothesis is that the
open family covers the manifold; no acyclicity or quasi-isomorphism
is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
variable {M : Type} [TopologicalSpace M] {J : Type} (U : J → Opens M)

lemma smallContinuousSingularRelativeComplex_acyclic
    (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    (smallContinuousSingularRelativeComplex (M := M) U).Acyclic :=
  ChainLocalNilpotence.acyclic_of_homotopy_and_local_nilpotence
    (smallContinuousSingularRelativeSubdivision U)
    (smallContinuousSingularRelativeSubdivisionHomotopy U)
    (smallContinuousSingularRelativeSubdivision_locally_nilpotent U hcover)

lemma smallContinuousSingularChainInclusion_quasiIso
    (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    QuasiIso (smallContinuousSingularChainInclusion (M := M) U) := by
  exact RelativeAcyclicQuasiIso.quasiIso_of_acyclic_quotient
    (smallContinuousSingularShortComplex_shortExact U)
    (smallContinuousSingularRelativeComplex_acyclic U hcover)

end CodexAIGC.MixedHodge.ContinuousSingular


