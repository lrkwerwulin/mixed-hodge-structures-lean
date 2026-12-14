import CodexAIGCKahlerGivenHermitianOperators
import CodexAIGCKahlerFormComplexification
import Mathlib.LinearAlgebra.Multilinear.Basis

/-! Comparison of the intrinsic Hermitian Kähler bivector and adjoint
operators with an orthonormal paired frame. -/
noncomputable section
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
namespace GivenHermitianJ
open ExteriorFrameMetric
variable {M : Type*} [AddCommGroup M] [Module ℝ M]
  [FiniteDimensional ℝ M]
attribute [local instance] pairedFrameIndexLinearOrder

theorem omega_eq_frame (h : GivenHermitianJ M) :
    h.omega = realKahlerDegree h.pairedFrame := by
  apply (h.exteriorMetric_injective 2)
  have he : h.exteriorMetric 2 h.omega = h.kahlerFunctional := by
    change h.exteriorMetricEquiv 2 ((h.exteriorMetricEquiv 2).symm _) = _
    exact (h.exteriorMetricEquiv 2).apply_symm_apply _
  rw [he]
  apply exteriorPower.linearMap_ext
  rw [kahlerFunctional, exteriorPower.alternatingMapLinearEquiv_comp_ιMulti]
  apply AlternatingMap.coe_multilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin 2 => h.pairedFrame)
  intro v
  change h.metric (h.complexStructure (h.pairedFrame (v 0)))
    (h.pairedFrame (v 1)) =
      h.exteriorMetric 2 (realKahlerDegree h.pairedFrame)
        (exteriorPower.ιMulti ℝ 2 (fun i => h.pairedFrame (v i)))
  rw [← h.pairedFrame_complexStructure, ← h.pairedFrame_metric,
    h.exteriorMetric_eq_frame]
  obtain ⟨a,i,hv0⟩ : ∃ a i, v 0 = (a,i) := ⟨(v 0).1,(v 0).2,rfl⟩
  obtain ⟨c,j,hv1⟩ : ∃ c j, v 1 = (c,j) := ⟨(v 1).1,(v 1).2,rfl⟩
  fin_cases i <;> fin_cases j <;>
    simp [eq_comm,hv0,hv1,Prod.mk.injEq,realKahlerDegree, map_sum, exteriorMetric_ιMulti,
      Matrix.det_fin_two, Matrix.of_apply, basisMetric_basis,
      frameComplexStructure_zero, frameComplexStructure_one]

theorem raisingEnd_eq_frame (h : GivenHermitianJ M) :
    h.raisingEnd = frameLefschetzRaising h.pairedFrame := by
  apply LinearMap.ext
  intro x
  change (h.omega : ExteriorAlgebra ℝ M) * x = _
  rw [h.omega_eq_frame, realKahlerDegree_coe, frameLefschetzRaising_wedge]

theorem degreeRaising_eq_frame (h : GivenHermitianJ M) (k : ℕ) :
    h.degreeRaising k = degreeLefschetzRaising h.pairedFrame k := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change h.raisingEnd x = _
  rw [h.raisingEnd_eq_frame, degreeLefschetzRaising_coe]

theorem degreeLowering_eq_frame (h : GivenHermitianJ M) (k : ℕ) :
    h.degreeLowering k = degreeLefschetzLowering h.pairedFrame k := by
  apply LinearMap.ext
  intro y
  apply h.exteriorMetric_injective k
  apply LinearMap.ext
  intro x
  rw [← h.exteriorMetric_symmetric k x, ← h.degreeRaising_adjoint,
    h.degreeRaising_eq_frame, h.exteriorMetric_eq_frame,
    degreeLefschetz_adjoint, ← h.exteriorMetric_eq_frame]
  exact h.exteriorMetric_symmetric k _ _
end GivenHermitianJ
end CodexAIGC.MixedHodge.KahlerCovectorOperators