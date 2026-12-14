import CodexAIGCManifoldDeRhamPullback
import Mathlib.Geometry.Manifold.Sheaf.Basic

/-! Restrictions on actual open submanifolds are genuine manifold pullbacks. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open TopologicalSpace CategoryTheory
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
universe u
variable {E H M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def openFormRestriction {U V : Opens M} (h : U ≤ V) (n : ℕ) :
    SmoothForm (M := V) I n →ₗ[ℝ] SmoothForm (M := U) I n :=
  pullbackLinear I I n (Opens.inclusion h) (contMDiff_inclusion h)

theorem openFormRestriction_apply {U V : Opens M} (h : U ≤ V) (n : ℕ)
    (α : SmoothForm (M := V) I n) (x : U) (v : Fin n → TangentSpace I x) :
    openFormRestriction I h n α x v =
      α (Opens.inclusion h x) (fun i => mfderiv I I (Opens.inclusion h) x (v i)) := rfl

theorem openFormRestriction_id (U : Opens M) (n : ℕ)
    (α : SmoothForm (M := U) I n) :
    openFormRestriction I le_rfl n α = α := by
  change pullback I I id contMDiff_id α = α
  exact pullback_id I α

theorem openFormRestriction_comp {U V W : Opens M} (hUV : U ≤ V) (hVW : V ≤ W)
    (n : ℕ) (α : SmoothForm (M := W) I n) :
    openFormRestriction I hUV n (openFormRestriction I hVW n α) =
      openFormRestriction I (hUV.trans hVW) n α := by
  exact (pullback_comp I I I (Opens.inclusion hUV) (contMDiff_inclusion hUV)
    (Opens.inclusion hVW) (contMDiff_inclusion hVW) α).symm

theorem exteriorDerivative_openFormRestriction {U V : Opens M} (h : U ≤ V)
    (n : ℕ) (α : SmoothForm (M := V) I n) :
    exteriorDerivative I (openFormRestriction I h n α) =
      openFormRestriction I h (n+1) (exteriorDerivative I α) :=
  exteriorDerivative_pullback I I (Opens.inclusion h) (contMDiff_inclusion h) α

def openDeRhamRestriction {U V : Opens M} (h : U ≤ V) :
    manifoldDeRhamComplex (M := V) I ⟶ manifoldDeRhamComplex (M := U) I :=
  manifoldDeRhamPullback I I (Opens.inclusion h) (contMDiff_inclusion h)

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
