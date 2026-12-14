import CodexAIGCSmoothSingularBallHomotopy
import CodexAIGCSmoothSingularConstantFactorization
import CodexAIGCNativeChainDualHomotopy

/-! Positive native smooth singular cohomology of a real normed open ball
vanishes by the actual open-time affine contraction and point factorization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma ballSmoothSingularCochain_isZero_homology (a : E) (r : ℝ) (hr : 0 < r)
    (n : ℕ) (hn : n ≠ 0) :
    IsZero ((smoothSingularCochainComplex (M := ballOpen a r) 𝓘(ℝ,E)).homology n) := by
  have hc := (ballSmoothSingularHomotopy a r hr).chainComplexMap (ModuleCat.of ℝ ℝ)
  have hh := dualChainHomotopy_homologyMap_eq hc n
  change homologyMap
    (smoothSingularCochainPullback (M := ballOpen a r) 𝓘(ℝ,E) 𝓘(ℝ,E) id contMDiff_id) n =
      homologyMap (smoothSingularCochainPullback 𝓘(ℝ,E) 𝓘(ℝ,E)
        (fun _ => (⟨a,by simpa [ballOpen] using hr⟩ : ballOpen a r)) contMDiff_const) n at hh
  rw [smoothSingularCochainPullback_id,homologyMap_id,
    smoothSingularConstantCochain_homologyMap_zero 𝓘(ℝ,E)
      (⟨a,by simpa [ballOpen] using hr⟩ : ballOpen a r) n hn] at hh
  exact (IsZero.iff_id_eq_zero _).mpr hh

lemma ballSmoothSingularCochain_exactAt (a : E) (r : ℝ) (hr : 0 < r)
    (n : ℕ) (hn : n ≠ 0) :
    (smoothSingularCochainComplex (M := ballOpen a r) 𝓘(ℝ,E)).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact ballSmoothSingularCochain_isZero_homology a r hr n hn

end CodexAIGC.MixedHodge.SmoothSingular
