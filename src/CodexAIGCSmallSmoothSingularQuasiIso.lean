import CodexAIGCSmallSmoothSingularRelativeLocalNilpotence
import CodexAIGCSmallSmoothSingularShortExact
import CodexAIGCRelativeAcyclicQuasiIso

/-! Actual cover-small smooth singular chains compute the full native
smooth singular homology. The only additional hypothesis is that the
open family covers the manifold; no acyclicity or quasi-isomorphism
is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {J : Type} (U : J → Opens M)

lemma smallSmoothSingularRelativeComplex_acyclic
    (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    (smallSmoothSingularRelativeComplex (M := M) I U).Acyclic :=
  ChainLocalNilpotence.acyclic_of_homotopy_and_local_nilpotence
    (smallSmoothSingularRelativeSubdivision I U)
    (smallSmoothSingularRelativeSubdivisionHomotopy I U)
    (smallSmoothSingularRelativeSubdivision_locally_nilpotent I U hcover)

lemma smallSmoothSingularChainInclusion_quasiIso
    (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    QuasiIso (smallSmoothSingularChainInclusion (M := M) I U) := by
  exact RelativeAcyclicQuasiIso.quasiIso_of_acyclic_quotient
    (smallSmoothSingularShortComplex_shortExact I U)
    (smallSmoothSingularRelativeComplex_acyclic I U hcover)

end CodexAIGC.MixedHodge.SmoothSingular