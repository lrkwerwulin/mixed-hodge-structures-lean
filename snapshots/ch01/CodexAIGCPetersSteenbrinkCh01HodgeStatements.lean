import CodexAIGCVoisinCh05NativeDensityHodgeDirectSum
import CodexAIGCVoisinCh05NativeDensityDeRhamComparison

/-!
Peters--Steenbrink, Chapter 1, Theorem 1.1.

The underlying spaces, exterior derivative, metric adjoint, L2 pairing and
de Rham quotient are the actual Voisin implementations. A statement is a
Prop, independently of whether a proof is exported below. No new axiom is
introduced. Reused proofs retain Voisin's registered analysis dependencies.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Module Bundle
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch01
open CodexAIGC.MixedHodge.ManifoldDifferentialForms
open CodexAIGC.Voisin.Ch04 CodexAIGC.Voisin.Ch05.Density

section Riemannian
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
  [T2Space M] [CompactSpace M]
local notation "I" => 𝓘(ℝ,Fin n → ℝ)
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
abbrev RiemannianMetricData := ContMDiffRiemannianMetric 𝓘(ℝ,Fin n → ℝ) ∞ (Fin n → ℝ)
  (TangentSpace 𝓘(ℝ,Fin n → ℝ) : M → Type _)

/-- The harmonic part of the genuine three-summand decomposition. -/
def harmonicProjection (riemannMetric : RiemannianMetricData (n := n) (M := M)) (k : ℕ) : SmoothForm (M := M) I k →ₗ[ℝ] nativeDensityHarmonicForms (n := n) (M := M) riemannMetric k :=
  (LinearMap.fst ℝ (nativeDensityHarmonicForms (n := n) (M := M) riemannMetric k)
    (LinearMap.range (smoothRealBoundaryMap (M := M) I k) ×
      LinearMap.range (nativeDensityCodifferentialGlobal (n := n) (M := M) riemannMetric k))).comp
        (nativeDensityHodgeDirectSumEquiv (n := n) (M := M) riemannMetric k).symm.toLinearMap

/-- Full statement 1.1, including the normalization of the map induced by
the actual harmonic projection on actual closed-form classes. -/
def statement_1_1 (riemannMetric : RiemannianMetricData (n := n) (M := M)) (k : ℕ) : Prop :=
  FiniteDimensional ℝ (nativeDensityHarmonicForms (n := n) (M := M) riemannMetric k) ∧
  ∃ H : SmoothForm (M := M) I k →ₗ[ℝ] nativeDensityHarmonicForms (n := n) (M := M) riemannMetric k,
  (∀ α : SmoothForm (M := M) I k, ∀ η : nativeDensityHarmonicForms (n := n) (M := M) riemannMetric k,
    nativeDensityL2Pairing (n := n) (M := M) (k := k) riemannMetric
      (α - (H α : SmoothForm (M := M) I k)) η = 0) ∧
  (∃ e : (nativeDensityHarmonicForms (n := n) (M := M) riemannMetric k ×
      (LinearMap.range (smoothRealBoundaryMap (M := M) I k) ×
        LinearMap.range (nativeDensityCodifferentialGlobal (n := n) (M := M) riemannMetric k))) ≃ₗ[ℝ] SmoothForm (M := M) I k,
    (∀ x, e x = (x.1 : SmoothForm (M := M) I k) +
      (x.2.1 : SmoothForm (M := M) I k) + (x.2.2 : SmoothForm (M := M) I k)) ∧
    (∀ (h : nativeDensityHarmonicForms (n := n) (M := M) riemannMetric k)
       (b : LinearMap.range (smoothRealBoundaryMap (M := M) I k))
       (c : LinearMap.range (nativeDensityCodifferentialGlobal (n := n) (M := M) riemannMetric k)),
      nativeDensityL2Pairing (n := n) (M := M) (k := k) riemannMetric h b = 0 ∧
      nativeDensityL2Pairing (n := n) (M := M) (k := k) riemannMetric h c = 0 ∧
      nativeDensityL2Pairing (n := n) (M := M) (k := k) riemannMetric b c = 0)) ∧
  (∃ e : SmoothRealDeRhamCohomology (M := M) I k ≃ₗ[ℝ] nativeDensityHarmonicForms (n := n) (M := M) riemannMetric k,
    ∀ α : smoothRealClosedForms (M := M) I k,
      e (smoothRealDeRhamClass (M := M) I k α) = H α)

/-- Existing finite-dimensionality result, with its actual metric input. -/
theorem theorem_1_1_finite (riemannMetric : RiemannianMetricData (n := n) (M := M)) (k : ℕ) :
    FiniteDimensional ℝ (nativeDensityHarmonicForms (n := n) (M := M) riemannMetric k) :=
  nativeDensityHarmonicForms_finiteDimensional (n := n) (M := M) riemannMetric k

/-- Existing concrete direct-sum isomorphism. -/
def theorem_1_1_directSum (riemannMetric : RiemannianMetricData (n := n) (M := M)) (k : ℕ) := nativeDensityHodgeDirectSumEquiv (n := n) (M := M) riemannMetric k

/-- The natural de Rham-to-harmonic isomorphism, not an arbitrary
isomorphism between spaces of the same dimension. -/
def theorem_1_1_deRham (riemannMetric : RiemannianMetricData (n := n) (M := M)) (k : ℕ) :
    SmoothRealDeRhamCohomology (M := M) I k ≃ₗ[ℝ] nativeDensityHarmonicForms (n := n) (M := M) riemannMetric k :=
  (nativeDensityHarmonicDeRhamEquiv (n := n) (M := M) riemannMetric k).symm

end Riemannian
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch01
