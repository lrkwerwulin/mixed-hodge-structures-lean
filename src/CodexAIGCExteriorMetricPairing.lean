import CodexAIGCKahlerCovectorOperators
import Mathlib.LinearAlgebra.ExteriorPower.Pairing

/-! The frame metric on actual exterior powers is the exterior functor
applied to the original metric followed by the canonical dual pairing.
Consequently it is independent of the chosen orthonormal frame. -/
noncomputable section
namespace CodexAIGC.MixedHodge.ExteriorFrameMetric
variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  [AddCommGroup M] [Module ℝ M]

omit [LinearOrder ι] in
theorem basisMetric_basis_coord (b : Module.Basis ι ℝ M) (i : ι) :
    basisMetric b (b i) = b.coord i := by
  apply b.ext
  intro j
  simp [basisMetric_basis, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, eq_comm]

def metricExteriorDual (g : M →ₗ[ℝ] Module.Dual ℝ M) (k : ℕ) :
    (⋀[ℝ]^k M) →ₗ[ℝ] Module.Dual ℝ (⋀[ℝ]^k M) :=
  (exteriorPower.pairingDual ℝ M k).comp (exteriorPower.map k g)

theorem metricExteriorDual_basis (b : Module.Basis ι ℝ M) (k : ℕ)
    (s : Set.powersetCard ι k) :
    metricExteriorDual (basisMetric b) k (b.exteriorPower k s) =
      exteriorPower.ιMultiDual ℝ k b s := by
  rw [metricExteriorDual, LinearMap.comp_apply, exteriorPower.basis_apply]
  change exteriorPower.pairingDual ℝ M k
    (exteriorPower.map k (basisMetric b)
      (exteriorPower.ιMulti ℝ k (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s))) = _
  rw [exteriorPower.map_apply_ιMulti]
  have h : basisMetric b ∘ b = b.coord := by
    funext i
    exact basisMetric_basis_coord b i
  rw [← Function.comp_assoc, h]
  rfl

theorem exteriorMetric_eq_dualPairing (b : Module.Basis ι ℝ M) (k : ℕ) :
    exteriorMetric b k = metricExteriorDual (basisMetric b) k := by
  apply (b.exteriorPower k).ext
  intro s
  rw [metricExteriorDual_basis]
  apply (b.exteriorPower k).ext
  intro t
  change basisMetric (b.exteriorPower k) (b.exteriorPower k s) (b.exteriorPower k t) = _
  rw [basisMetric_basis, exteriorPower.basis_apply]
  by_cases h : s = t
  · subst t
    simp only [ite_true]
    exact (exteriorPower.ιMultiDual_apply_diag ℝ k b s).symm
  · simp only [h, ite_false]
    exact (exteriorPower.ιMultiDual_apply_nondiag ℝ k b s t h).symm

theorem exteriorMetric_ιMulti (b : Module.Basis ι ℝ M) (k : ℕ)
    (v w : Fin k → M) :
    exteriorMetric b k (exteriorPower.ιMulti ℝ k v) (exteriorPower.ιMulti ℝ k w) =
      Matrix.det (Matrix.of (fun i j => basisMetric b (v j) (w i))) := by
  rw [exteriorMetric_eq_dualPairing]
  simp only [metricExteriorDual, LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
    exteriorPower.pairingDual_ιMulti_ιMulti, Function.comp_apply]

section OrthonormalFrames
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
omit [AddCommGroup M] [Module ℝ M] in
theorem exteriorMetric_orthonormal_independent
    (b c : OrthonormalBasis ι ℝ E) (k : ℕ) :
    exteriorMetric b.toBasis k = exteriorMetric c.toBasis k := by
  have h : basisMetric b.toBasis = basisMetric c.toBasis := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rw [KahlerCovectorOperators.basisMetric_orthonormal,
      KahlerCovectorOperators.basisMetric_orthonormal]
  rw [exteriorMetric_eq_dualPairing, exteriorMetric_eq_dualPairing, h]
end OrthonormalFrames
end CodexAIGC.MixedHodge.ExteriorFrameMetric