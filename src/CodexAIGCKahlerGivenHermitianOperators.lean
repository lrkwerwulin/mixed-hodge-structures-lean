import CodexAIGCKahlerGivenHermitianOmega
import CodexAIGCKahlerMetricAdjoint

/-! Wedge multiplication by the intrinsic Kähler bivector and its actual
metric adjoint on each exterior degree. -/
noncomputable section
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
namespace GivenHermitianJ
variable {M : Type*} [AddCommGroup M] [Module ℝ M]
  [FiniteDimensional ℝ M]
attribute [local instance] pairedFrameIndexLinearOrder

def raisingEnd (h : GivenHermitianJ M) : Module.End ℝ (ExteriorAlgebra ℝ M) :=
  (Algebra.lmul ℝ (ExteriorAlgebra ℝ M)).toLinearMap h.omega

theorem raisingEnd_degree (h : GivenHermitianJ M) (k : ℕ)
    (x : ⋀[ℝ]^k M) : h.raisingEnd x ∈ (⋀[ℝ]^(k+2) M) := by
  change (h.omega : ExteriorAlgebra ℝ M) * x ∈
    (LinearMap.range (ExteriorAlgebra.ι ℝ))^(k+2)
  rw [show k+2=2+k by omega, pow_add]
  exact Submodule.mul_mem_mul h.omega.property x.property

def degreeRaising (h : GivenHermitianJ M) (k : ℕ) :
    (⋀[ℝ]^k M) →ₗ[ℝ] (⋀[ℝ]^(k+2) M) where
  toFun x := ⟨h.raisingEnd x,h.raisingEnd_degree k x⟩
  map_add' x y := by apply Subtype.ext; exact map_add h.raisingEnd (x : ExteriorAlgebra ℝ M) (y : ExteriorAlgebra ℝ M)
  map_smul' r x := by apply Subtype.ext; exact map_smul h.raisingEnd r (x : ExteriorAlgebra ℝ M)

def degreeLowering (h : GivenHermitianJ M) (k : ℕ) :
    (⋀[ℝ]^(k+2) M) →ₗ[ℝ] (⋀[ℝ]^k M) :=
  (h.exteriorMetricEquiv k).symm.toLinearMap.comp
    ((h.degreeRaising k).dualMap.comp (h.exteriorMetricEquiv (k+2)).toLinearMap)

theorem degreeLowering_metric (h : GivenHermitianJ M) (k : ℕ)
    (y : ⋀[ℝ]^(k+2) M) :
    h.exteriorMetric k (h.degreeLowering k y) =
      (h.degreeRaising k).dualMap (h.exteriorMetric (k+2) y) := by
  change h.exteriorMetricEquiv k ((h.exteriorMetricEquiv k).symm _) = _
  exact (h.exteriorMetricEquiv k).apply_symm_apply _

theorem exteriorMetric_symmetric (h : GivenHermitianJ M) (k : ℕ)
    (x y : ⋀[ℝ]^k M) : h.exteriorMetric k x y = h.exteriorMetric k y x := by
  rw [h.exteriorMetric_eq_frame]
  exact ExteriorFrameMetric.basisMetric_symmetric _ x y

theorem degreeRaising_adjoint (h : GivenHermitianJ M) (k : ℕ)
    (x : ⋀[ℝ]^k M) (y : ⋀[ℝ]^(k+2) M) :
    h.exteriorMetric (k+2) (h.degreeRaising k x) y =
      h.exteriorMetric k x (h.degreeLowering k y) := by
  rw [h.exteriorMetric_symmetric k x, h.degreeLowering_metric]
  exact h.exteriorMetric_symmetric (k+2) _ _
end GivenHermitianJ
end CodexAIGC.MixedHodge.KahlerCovectorOperators