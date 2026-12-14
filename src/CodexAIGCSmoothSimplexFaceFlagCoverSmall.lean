import CodexAIGCFaceFlagLebesgueSmallSupport
import CodexAIGCExtendedSimplexBarycentricPrecomposition
import CodexAIGCSmallSmoothSingularSimplicialSet

/-! Every actual smooth simplex has a uniform face-flag refinement depth
whose barycentric precompositions are cover-small. This is the geometric
support statement, not the signed chain-subdivision theorem. -/
noncomputable section
open scoped Manifold ContDiff
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} {J : Type}

lemma ExtendedSimplex.exists_iteratedFaceFlag_cover_small {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) (U : J → Opens M)
    (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    ∃ k : ℕ, ∀ F : ℕ → FiniteFaceFlag n,
      IsCoverSmall I U (op (SimplexCategory.mk n))
        (s.barycentricPrecompose
          (iteratedSimplexFaceFlagVertices (fun i => stdSimplex.vertex i) F k)).smoothSimplex := by
  obtain ⟨k,hk⟩ := exists_faceFlag_cover_small (s.continuousSimplex I)
    (s.continuousSimplex I).continuous (fun j => (U j : Set M))
    (fun j => (U j).isOpen) (fun x => hcover ((s.continuousSimplex I) x))
  refine ⟨k,fun F => ?_⟩
  obtain ⟨j,hj⟩ := hk F
  refine ⟨j,fun x => ?_⟩
  change (s.barycentricPrecompose
    (iteratedSimplexFaceFlagVertices (fun i => stdSimplex.vertex i) F k)).continuousSimplex I x ∈ U j
  rw [ExtendedSimplex.barycentricPrecompose_continuousSimplex]
  exact hj ⟨x,rfl⟩

lemma exists_smoothSimplex_faceFlag_cover_small {n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)))
    (U : J → Opens M) (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    ∃ k : ℕ, ∀ F : ℕ → FiniteFaceFlag n,
      IsCoverSmall I U (op (SimplexCategory.mk n))
        (σ.2.choose.barycentricPrecompose
          (iteratedSimplexFaceFlagVertices (fun i => stdSimplex.vertex i) F k)).smoothSimplex :=
  σ.2.choose.exists_iteratedFaceFlag_cover_small U hcover

end CodexAIGC.MixedHodge.SmoothSingular
