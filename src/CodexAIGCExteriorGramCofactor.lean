import CodexAIGCExteriorMetricPairing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Actual Gram determinant expansion for creation. Together with the
actual signed contraction formula this derives, rather than assumes,
the metric adjoint relation. -/
noncomputable section
namespace CodexAIGC.MixedHodge.ExteriorFrameMetric
variable {M : Type*} [AddCommGroup M] [Module ℝ M]

theorem gram_creation_cofactor (g : M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (k : ℕ)
    (v : M) (w : Fin k → M) (z : Fin (k + 1) → M) :
    Matrix.det (Matrix.of (fun (i j : Fin (k + 1)) => g ((Fin.cons v w : Fin (k + 1) → M) j) (z i))) =
      ∑ i : Fin (k + 1), ((-1 : ℝ) ^ i.val * g v (z i)) *
        Matrix.det (Matrix.of (fun (r s : Fin k) => g (w s) (z (i.succAbove r)))) := by
  rw [Matrix.det_succ_column_zero]
  apply Finset.sum_congr rfl
  intro i _
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

theorem exteriorMetric_creation_ιMulti_cofactor (b : Module.Basis ι ℝ M)
    (k : ℕ) (v : M) (w : Fin k → M) (z : Fin (k + 1) → M) :
    exteriorMetric b (k + 1)
        (exteriorPower.ιMulti ℝ (k + 1) (Fin.cons v w))
        (exteriorPower.ιMulti ℝ (k + 1) z) =
      ∑ i : Fin (k + 1), ((-1 : ℝ) ^ i.val * basisMetric b v (z i)) *
        exteriorMetric b k (exteriorPower.ιMulti ℝ k w)
          (exteriorPower.ιMulti ℝ k (i.removeNth z)) := by
  simp_rw [exteriorMetric_ιMulti]
  exact gram_creation_cofactor (basisMetric b) k v w z

end CodexAIGC.MixedHodge.ExteriorFrameMetric