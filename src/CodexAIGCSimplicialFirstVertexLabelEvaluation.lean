import CodexAIGCSimplicialCochainLinearLift
import CodexAIGCSmoothSingularDegreeOneStokes

/-! First-vertex labels give a genuine linear cochain assignment from
local evaluation maps. These are intermediate evaluation data; a global
sheafification representative is not assumed or asserted here. -/
noncomputable section
open scoped Manifold ContDiff
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains
variable {E H M J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]
  (V : J → Opens M) (hcover : ∀ x : M, ∃ j, x ∈ V j)

def firstVertexLabel (n : ℕ)
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n))) : J :=
  Classical.choose (hcover (smoothSingularVertex σ 0))

omit [IsManifold I ∞ M] [I.Boundaryless] in
lemma firstVertexLabel_mem (n : ℕ)
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n))) :
    smoothSingularVertex σ 0 ∈ V (firstVertexLabel I V hcover n σ) :=
  Classical.choose_spec (hcover (smoothSingularVertex σ 0))

def labelledSimplexEvaluation {A : Type} [AddCommGroup A] [Module ℝ A] (n : ℕ)
    (P : J → (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)) → Prop)
    (ev : ∀ j σ, P j σ → A →ₗ[ℝ] ℝ)
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n))) : A →ₗ[ℝ] ℝ := by
  classical
  let j := firstVertexLabel I V hcover n σ
  exact if h : P j σ then ev j σ h else 0

def labelledSimplexCochain {A : Type} [AddCommGroup A] [Module ℝ A] (n : ℕ)
    (P : J → (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)) → Prop)
    (ev : ∀ j σ, P j σ → A →ₗ[ℝ] ℝ) :=
  simplexCochainLinear (smoothSingularSet (M := M) I) n
    (labelledSimplexEvaluation I V hcover n P ev)

end CodexAIGC.MixedHodge.SmoothSingular
