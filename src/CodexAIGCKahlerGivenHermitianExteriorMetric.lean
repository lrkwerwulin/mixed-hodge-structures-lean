import CodexAIGCKahlerGivenHermitianPairedFrame
import CodexAIGCExteriorMetricPairing

/-! The metric induced by a given positive Hermitian datum on actual real
exterior powers, defined intrinsically by exterior functoriality and dual
pairing. A paired orthonormal frame is chosen only for comparison. -/
noncomputable section
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open ExteriorFrameMetric
attribute [local instance] pairedFrameIndexLinearOrder
namespace GivenHermitianJ
variable {M : Type*} [AddCommGroup M] [Module ℝ M]
  [FiniteDimensional ℝ M]

def dimension (h : GivenHermitianJ M) : ℕ := h.exists_pairedFrame.choose

def pairedFrame (h : GivenHermitianJ M) : PairedFrame h.dimension M :=
  h.exists_pairedFrame.choose_spec.choose

theorem pairedFrame_metric (h : GivenHermitianJ M) :
    basisMetric h.pairedFrame = h.metric :=
  h.exists_pairedFrame.choose_spec.choose_spec.1

theorem pairedFrame_complexStructure (h : GivenHermitianJ M) :
    frameComplexStructure h.pairedFrame = h.complexStructure :=
  h.exists_pairedFrame.choose_spec.choose_spec.2.1

def exteriorMetric (h : GivenHermitianJ M) (k : ℕ) :
    (⋀[ℝ]^k M) →ₗ[ℝ] Module.Dual ℝ (⋀[ℝ]^k M) :=
  ExteriorFrameMetric.metricExteriorDual h.metric k

theorem exteriorMetric_eq_frame (h : GivenHermitianJ M) (k : ℕ) :
    h.exteriorMetric k = ExteriorFrameMetric.exteriorMetric h.pairedFrame k := by
  rw [ExteriorFrameMetric.exteriorMetric_eq_dualPairing,
    h.pairedFrame_metric]
  rfl

omit [FiniteDimensional ℝ M] in
theorem exteriorMetric_determinant (h : GivenHermitianJ M) (k : ℕ)
    (v w : Fin k → M) :
    h.exteriorMetric k (exteriorPower.ιMulti ℝ k v)
      (exteriorPower.ιMulti ℝ k w) =
      Matrix.det (Matrix.of (fun i j => h.metric (v j) (w i))) := by
  simp only [exteriorMetric, ExteriorFrameMetric.metricExteriorDual,
    LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
    exteriorPower.pairingDual_ιMulti_ιMulti, Function.comp_apply]

theorem exteriorMetric_positive (h : GivenHermitianJ M) (k : ℕ)
    {x : ⋀[ℝ]^k M} (hx : x ≠ 0) : 0 < h.exteriorMetric k x x := by
  rw [h.exteriorMetric_eq_frame]
  exact ExteriorFrameMetric.exteriorMetric_positive h.pairedFrame k hx
end GivenHermitianJ
end CodexAIGC.MixedHodge.KahlerCovectorOperators