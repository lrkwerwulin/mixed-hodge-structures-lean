import CodexAIGCExtendedSimplexCubeFacePullback
import CodexAIGCCubicalStokesNeighborhood
import CodexAIGCModelOpenFormCoordinates

/-! A genuine simplex extension supplies its own smooth cubical form
on the actual preimage neighborhood, to which cubical Stokes applies. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open TopologicalSpace Set BoxIntegral MeasureTheory
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [I.Boundaryless]

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem ExtendedSimplex.unitCube_mem_cubeDomain {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) (x : Fin n → ℝ)
    (hx : ∀ j, x j ∈ Icc (0:ℝ) 1) : x ∈ s.cubeDomain :=
  s.contains ⟨cubeSimplexPolynomial n x,cubeSimplexPolynomial_mem n x hx⟩

def ExtendedSimplex.cubeForm {n k : ℕ} (s : ExtendedSimplex (M := M) I n)
    (α : SmoothForm (M := M) I k) : SmoothForm (M := s.cubeDomain) 𝓘(ℝ,Fin n → ℝ) k :=
  pullback 𝓘(ℝ,Fin n → ℝ) I s.cubeExtension s.cubeExtension_contMDiff α

omit [I.Boundaryless] in
theorem ExtendedSimplex.cubeForm_neighborhoodStokes {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+1))
    (α : SmoothForm (M := M) I n) (B : Box (Fin (n+1)))
    (hB : B.Icc ⊆ (s.cubeDomain : Set (Fin (n+1) → ℝ))) :
    (∫ x in (B : Set (Fin (n+1) → ℝ)),
      extDeriv (modelNativeFormExtension s.cubeDomain n (s.cubeForm α)) x
        (cubeCoordinateFrame n)) =
      cubicalBoundaryBochnerIntegral B
        (modelNativeFormExtension s.cubeDomain n (s.cubeForm α)) := by
  exact cubicalStokes_bochner_neighborhood B _ s.cubeDomain.isOpen hB
    (modelNativeFormExtension_contDiffOn s.cubeDomain n (s.cubeForm α))

end CodexAIGC.MixedHodge.SmoothSingular
