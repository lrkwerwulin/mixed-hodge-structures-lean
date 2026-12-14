import CodexAIGCKahlerGivenHermitianSourceOperators
import CodexAIGCKahlerHardLefschetzBidegree
import CodexAIGCKahlerComplexExteriorPrimitiveDecomposition

/-! Pointwise source-convention Lefschetz powers and primitive covectors,
with actual intrinsic Kähler multiplication and genuine metric adjoint. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
namespace GivenHermitianJ
open RealComplexification
variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
attribute [local instance] pairedFrameIndexLinearOrder

def sourceLoweringOnDegree (h : GivenHermitianJ M) (k : ℕ) :
    (⋀[ℝ]^k M) →ₗ[ℝ] ExteriorAlgebra ℝ M :=
  -((frameLefschetzLowering h.pairedFrame).domRestrict (⋀[ℝ]^k M))

theorem sourceLoweringOnDegree_adjoints (h : GivenHermitianJ M) (k : ℕ)
    (x : ⋀[ℝ]^(k+2) M) :
    h.sourceLoweringOnDegree (k+2) x = (h.sourceDegreeLowering k x : ExteriorAlgebra ℝ M) := by
  rw [sourceDegreeLowering,h.degreeLowering_eq_frame]
  change -(frameLefschetzLowering h.pairedFrame x) =
    -((degreeLefschetzLowering h.pairedFrame k x : ⋀[ℝ]^k M) : ExteriorAlgebra ℝ M)
  rw [degreeLefschetzLowering_coe]

def sourcePrimitive (h : GivenHermitianJ M) (k : ℕ) : Submodule ℝ (⋀[ℝ]^k M) :=
  LinearMap.ker (h.sourceLoweringOnDegree k)

theorem sourcePrimitive_eq_frame (h : GivenHermitianJ M) (k : ℕ) :
    h.sourcePrimitive k = primitiveDegreeInDegree h.pairedFrame k := by
  rw [primitiveDegreeInDegree_eq_kernel]
  ext x
  simp [sourcePrimitive,sourceLoweringOnDegree]

theorem sourcePrimitive_high_eq_bot (h : GivenHermitianJ M) (k : ℕ)
    (hk : h.dimension < k) : h.sourcePrimitive k = ⊥ := by
  rw [h.sourcePrimitive_eq_frame]
  ext x
  constructor
  · intro hx
    change x = 0
    exact frame_primitive_high_degree_zero h.pairedFrame k x hk hx.1
  · intro hx
    have hx0 : x=0 := hx
    rw [hx0]
    exact Submodule.zero_mem _

theorem sourcePrimitive_iff_power_zero (h : GivenHermitianJ M) (k : ℕ)
    (hk : k ≤ h.dimension) (x : ⋀[ℝ]^k M) :
    x ∈ h.sourcePrimitive k ↔ h.sourceRaisingPower k (h.dimension-k+1) x = 0 := by
  rw [h.sourcePrimitive_eq_frame,primitiveDegreeInDegree_eq_kernel]
  change frameLefschetzLowering h.pairedFrame x = 0 ↔ _
  rw [frame_primitive_iff_raising_power_zero h.pairedFrame k x hk]
  rw [sourceRaisingPower,LinearMap.smul_apply,smul_eq_zero_iff_right
    (pow_ne_zero _ (by norm_num : (-1:ℝ)≠0))]
  constructor
  · intro hx
    apply Subtype.ext
    simpa only [degreeLefschetzRaisingPower_coe,ZeroMemClass.coe_zero] using hx
  · intro hx
    have he := congrArg (fun z : ⋀[ℝ]^(raisingDegree k (h.dimension-k+1)) M =>
      (z : ExteriorAlgebra ℝ M)) hx
    simpa only [degreeLefschetzRaisingPower_coe,ZeroMemClass.coe_zero] using he

def sourceHardLefschetzEquiv (h : GivenHermitianJ M) (k : ℕ) (hk : k ≤ h.dimension) :
    (⋀[ℝ]^k M) ≃ₗ[ℝ] (⋀[ℝ]^(2*h.dimension-k) M) :=
  (frameHardLefschetzEquiv h.pairedFrame k hk).trans
    (LinearEquiv.smulOfNeZero ℝ (⋀[ℝ]^(2*h.dimension-k) M) ((-1:ℝ)^(h.dimension-k))
      (pow_ne_zero _ (by norm_num)))

theorem sourceHardLefschetzEquiv_coe (h : GivenHermitianJ M) (k : ℕ)
    (hk : k ≤ h.dimension) (x : ⋀[ℝ]^k M) :
    (h.sourceHardLefschetzEquiv k hk x : ExteriorAlgebra ℝ M)=
      ((h.sourceRaisingEnd)^(h.dimension-k)) (x : ExteriorAlgebra ℝ M) := by
  change ((-1:ℝ)^(h.dimension-k)) • (frameHardLefschetzEquiv h.pairedFrame k hk x : ExteriorAlgebra ℝ M)=_
  rw [frameHardLefschetzEquiv_coe,sourceRaisingEnd,h.raisingEnd_eq_frame,neg_end_power_apply]

end GivenHermitianJ
end CodexAIGC.MixedHodge.KahlerCovectorOperators



