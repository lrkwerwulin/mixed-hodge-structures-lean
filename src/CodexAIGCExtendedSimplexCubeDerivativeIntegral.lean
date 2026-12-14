import CodexAIGCExtendedSimplexCubicalIntegralLinear
import CodexAIGCModelOpenFormExteriorDerivative

/-! The genuine native exterior derivative is transported to ambient
cube coefficients on the actual open neighborhood, then integrated. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open TopologicalSpace Set MeasureTheory BoxIntegral
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [I.Boundaryless]

theorem ExtendedSimplex.cubeForm_exteriorDerivative {n k : ℕ}
    (s : ExtendedSimplex (M := M) I n) (α : SmoothForm (M := M) I k) :
    s.cubeForm (exteriorDerivative I α) =
      exteriorDerivative 𝓘(ℝ,Fin n → ℝ) (s.cubeForm α) :=
  (exteriorDerivative_pullback 𝓘(ℝ,Fin n → ℝ) I
    s.cubeExtension s.cubeExtension_contMDiff α).symm

theorem ExtendedSimplex.cubeDerivative_extensionCoefficient {n k : ℕ}
    (s : ExtendedSimplex (M := M) I n) (α : SmoothForm (M := M) I k)
    (x : Fin n → ℝ) (hx : x ∈ s.cubeDomain) :
    modelNativeFormExtension s.cubeDomain (k+1) (s.cubeForm (exteriorDerivative I α)) x =
      extDeriv (modelNativeFormExtension s.cubeDomain k (s.cubeForm α)) x := by
  rw [s.cubeForm_exteriorDerivative]
  rw [show modelNativeFormExtension s.cubeDomain (k+1)
      (exteriorDerivative 𝓘(ℝ,Fin n → ℝ) (s.cubeForm α)) x =
      exteriorDerivative 𝓘(ℝ,Fin n → ℝ) (s.cubeForm α) ⟨x,hx⟩ from
        modelNativeFormExtension_apply _ _ _ ⟨x,hx⟩]
  rw [modelNativeExteriorDerivative_value]
  simp only [extDerivWithin, extDeriv, fderivWithin_of_isOpen s.cubeDomain.isOpen hx]

theorem ExtendedSimplex.cubeIntegral_derivative_boundary {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+1)) (α : SmoothForm (M := M) I n) :
    s.cubeIntegral (exteriorDerivative I α) =
      cubicalBoundaryBochnerIntegral (unitCubeBox (n+1))
        (modelNativeFormExtension s.cubeDomain n (s.cubeForm α)) := by
  unfold ExtendedSimplex.cubeIntegral
  trans ∫ x in (unitCubeBox (n+1) : Set (Fin (n+1) → ℝ)),
    extDeriv (modelNativeFormExtension s.cubeDomain n (s.cubeForm α)) x
      (cubeCoordinateFrame n)
  · apply setIntegral_congr_fun (Box.measurableSet_coe _)
    intro x hx
    dsimp only
    rw [s.cubeDerivative_extensionCoefficient α x
      (s.unitCubeBox_Icc_subset_cubeDomain ((unitCubeBox (n+1)).coe_subset_Icc hx))]
    rfl
  · exact s.cubeForm_neighborhoodStokes α _ s.unitCubeBox_Icc_subset_cubeDomain

end CodexAIGC.MixedHodge.SmoothSingular
