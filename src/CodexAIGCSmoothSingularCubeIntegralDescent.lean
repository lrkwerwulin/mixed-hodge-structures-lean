import CodexAIGCExtendedSimplexCubeInterior
import CodexAIGCSmoothSingularSimplicialSet
import CodexAIGCExtendedSimplexCubicalIntegralLinear

/-! Genuine all-degree integrals are independent of the smooth
neighborhood representative and descend linearly to smooth singular simplices. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open TopologicalSpace Set MeasureTheory CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [I.Boundaryless]

omit [I.Boundaryless] in
theorem ExtendedSimplex.cubeIntegral_eq_of_continuousSimplex_eq {n : ℕ}
    (s t : ExtendedSimplex (M := M) I n)
    (hst : s.continuousSimplex I = t.continuousSimplex I)
    (α : SmoothForm (M := M) I n) : s.cubeIntegral α = t.cubeIntegral α := by
  unfold ExtendedSimplex.cubeIntegral
  apply integral_congr_ae
  filter_upwards [cubeInterior_ae_unitCube n] with x hx
  exact s.cubeCoefficients_eq_on_interior t hst α x hx

def chosenSimplexExtension {n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n))) :
    ExtendedSimplex (M := M) I n := σ.2.choose

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem chosenSimplexExtension_spec {n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n))) :
    (chosenSimplexExtension σ).singularSimplex I = σ.1 := σ.2.choose_spec

def smoothSingularCubeIntegral {n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n))) :
    SmoothForm (M := M) I n →ₗ[ℝ] ℝ := (chosenSimplexExtension σ).cubeIntegralLinear

omit [I.Boundaryless] in
theorem smoothSingularCubeIntegral_extension {n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)))
    (s : ExtendedSimplex (M := M) I n) (hs : s.singularSimplex I = σ.1)
    (α : SmoothForm (M := M) I n) : smoothSingularCubeIntegral σ α = s.cubeIntegral α := by
  apply ExtendedSimplex.cubeIntegral_eq_of_continuousSimplex_eq
  have h := (chosenSimplexExtension_spec σ).trans hs.symm
  have h' := congrArg (TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk n))) h
  exact ((chosenSimplexExtension σ).singularSimplex_continuous I).symm.trans
    (h'.trans (s.singularSimplex_continuous I))

end CodexAIGC.MixedHodge.SmoothSingular
