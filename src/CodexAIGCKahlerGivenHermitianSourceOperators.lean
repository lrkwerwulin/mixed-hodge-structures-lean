import CodexAIGCKahlerGivenHermitianFrameComparison
import CodexAIGCKahlerGivenHermitianTypes
import CodexAIGCKahlerComplexPrimitiveCriterion

/-! Prepared literal covector convention: J is the pullback complex structure,
so the source Kähler bivector is the negative of the raw metric-dual g(Jx,y).
Pointwise only; no global harmonic or cohomology assertion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
namespace GivenHermitianJ
open RealComplexification
variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
attribute [local instance] pairedFrameIndexLinearOrder

def sourceOmega (h : GivenHermitianJ M) : ⋀[ℝ]^2 M := -h.omega

def sourceRaisingEnd (h : GivenHermitianJ M) : Module.End ℝ (ExteriorAlgebra ℝ M) :=
  -h.raisingEnd

def sourceDegreeRaising (h : GivenHermitianJ M) (k : ℕ) := -h.degreeRaising k

def sourceDegreeLowering (h : GivenHermitianJ M) (k : ℕ) := -h.degreeLowering k

theorem sourceRaisingEnd_wedge (h : GivenHermitianJ M) (x : ExteriorAlgebra ℝ M) :
    h.sourceRaisingEnd x = (h.sourceOmega : ExteriorAlgebra ℝ M)*x := by
  change -((h.omega : ExteriorAlgebra ℝ M)*x) = (- (h.omega : ExteriorAlgebra ℝ M))*x
  exact (neg_mul _ _).symm

theorem sourceDegreeRaising_adjoint (h : GivenHermitianJ M) (k : ℕ)
    (x : ⋀[ℝ]^k M) (y : ⋀[ℝ]^(k+2) M) :
    h.exteriorMetric (k+2) (h.sourceDegreeRaising k x) y =
      h.exteriorMetric k x (h.sourceDegreeLowering k y) := by
  simp only [sourceDegreeRaising,sourceDegreeLowering,LinearMap.neg_apply,map_neg,
    LinearMap.neg_apply,h.degreeRaising_adjoint]

 theorem sourceDegreeLowering_kernel (h : GivenHermitianJ M) (k : ℕ) :
    LinearMap.ker (h.sourceDegreeLowering k)=LinearMap.ker (h.degreeLowering k) := by
  ext x
  simp [sourceDegreeLowering]

def sourceRaisingPower (h : GivenHermitianJ M) (k r : ℕ) :
    (⋀[ℝ]^k M) →ₗ[ℝ] (⋀[ℝ]^(raisingDegree k r) M) :=
  ((-1:ℝ)^r) • degreeLefschetzRaisingPower h.pairedFrame k r

theorem neg_end_power_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Module.End ℝ V) (r : ℕ) (x : V) :
    ((-f)^r) x = ((-1:ℝ)^r) • ((f^r) x) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',Module.End.mul_apply,LinearMap.neg_apply,ih,map_smul,
      pow_succ' f r,Module.End.mul_apply,pow_succ]
    simp only [mul_smul,neg_smul,one_smul,smul_neg]

theorem sourceRaisingPower_coe (h : GivenHermitianJ M) (k r : ℕ)
    (x : ⋀[ℝ]^k M) :
    (h.sourceRaisingPower k r x : ExteriorAlgebra ℝ M) =
      ((h.sourceRaisingEnd)^r) (x : ExteriorAlgebra ℝ M) := by
  rw [sourceRaisingPower,LinearMap.smul_apply,Submodule.coe_smul,
    degreeLefschetzRaisingPower_coe,sourceRaisingEnd,h.raisingEnd_eq_frame,
    neg_end_power_apply]
theorem sourceRaisingPower_injective (h : GivenHermitianJ M) (k r : ℕ)
    (hk : k ≤ h.dimension) (hr : r ≤ h.dimension-k) :
    Function.Injective (h.sourceRaisingPower k r) := by
  intro x y he
  apply degreeLefschetzRaisingPower_injective h.pairedFrame k r hk hr
  exact (smul_right_injective _ (pow_ne_zero r (by norm_num : (-1:ℝ)≠0))) he

end GivenHermitianJ
end CodexAIGC.MixedHodge.KahlerCovectorOperators




