import CodexAIGCSmoothSingularSmoothMaps
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

/-! Actual barycentric time maps and neighborhood extensions for a
genuine globally smooth real-parameter homotopy. No simplicial homotopy
or chain contraction is assumed. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}

def simplexTimeMap {n : ℕ} (φ : Fin (n+1) → Fin 2) :
    (Fin (n+1) → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (1 : Fin 2)).comp (simplexAmbientMap φ)

theorem simplexTimeMap_apply {n : ℕ} (φ : Fin (n+1) → Fin 2)
    (x : Fin (n+1) → ℝ) :
    simplexTimeMap φ x = FunOnFinite.linearMap ℝ ℝ φ x 1 := rfl

theorem simplexTimeMap_zero {n : ℕ} (x : Fin (n+1) → ℝ) :
    simplexTimeMap (fun _ => (0 : Fin 2)) x = 0 := by
  rw [simplexTimeMap_apply, FunOnFinite.linearMap_apply_apply]
  simp

theorem simplexTimeMap_one {n : ℕ} (x : stdSimplex ℝ (Fin (n+1))) :
    simplexTimeMap (fun _ => (1 : Fin 2)) x = 1 := by
  rw [simplexTimeMap_apply, FunOnFinite.linearMap_apply_apply]
  simp

theorem simplexTimeMap_comp {m n : ℕ} (f : Fin (m+1) → Fin (n+1))
    (φ : Fin (n+1) → Fin 2) (x : Fin (m+1) → ℝ) :
    simplexTimeMap (φ ∘ f) x = simplexTimeMap φ (simplexAmbientMap f x) := by
  exact congrArg (fun L : (Fin (m+1) → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) => L x 1)
    (FunOnFinite.linearMap_comp ℝ ℝ f φ)

def ExtendedSimplex.homotopySlice {n : ℕ} (s : ExtendedSimplex (M := M) I n)
    (h : M × ℝ → N) (hh : ContMDiff (I.prod 𝓘(ℝ,ℝ)) J ∞ h)
    (φ : Fin (n+1) → Fin 2) : ExtendedSimplex (M := N) J n where
  neighborhood := s.neighborhood
  contains := s.contains
  extension x := h (s.extension x,simplexTimeMap φ x)
  smooth := hh.comp (s.smooth.prodMk
    ((simplexTimeMap φ).contDiff.contMDiff.comp contMDiff_subtype_val))

theorem ExtendedSimplex.homotopySlice_value {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) (h : M × ℝ → N)
    (hh : ContMDiff (I.prod 𝓘(ℝ,ℝ)) J ∞ h) (φ : Fin (n+1) → Fin 2)
    (x : stdSimplex ℝ (Fin (n+1))) :
    (s.homotopySlice h hh φ).continuousSimplex J x =
      h (s.continuousSimplex I x,(stdSimplex.map φ x : Fin 2 → ℝ) 1) := rfl

end CodexAIGC.MixedHodge.SmoothSingular


