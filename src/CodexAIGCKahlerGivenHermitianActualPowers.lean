import CodexAIGCKahlerGivenHermitianSourceFormula

/-! The source bidegree equivalence is induced by the actual signed
Lefschetz power on the given covector space, not a relabelled equivalence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
namespace GivenHermitianJ
open RealComplexification
variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
attribute [local instance] pairedFrameIndexLinearOrder

theorem sourceHardLefschetzEquiv_linear (h : GivenHermitianJ M) (k : ℕ)
    (hk : k≤h.dimension) :
    (h.sourceHardLefschetzEquiv k hk).toLinearMap =
      ((-1:ℝ)^(h.dimension-k)) • (frameHardLefschetzEquiv h.pairedFrame k hk).toLinearMap := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (h.sourceHardLefschetzEquiv k hk x : ExteriorAlgebra ℝ M)=
    ((-1:ℝ)^(h.dimension-k)) • (frameHardLefschetzEquiv h.pairedFrame k hk x : ExteriorAlgebra ℝ M)
  rw [h.sourceHardLefschetzEquiv_coe,sourceRaisingEnd,h.raisingEnd_eq_frame,neg_end_power_apply,frameHardLefschetzEquiv_coe]

theorem sourceHardLefschetzEquiv_baseChange (h : GivenHermitianJ M) (k : ℕ)
    (hk : k≤h.dimension) :
    (h.sourceHardLefschetzEquiv k hk).toLinearMap.baseChange ℂ =
      ((-1:ℂ)^(h.dimension-k)) •
        (frameHardLefschetzEquiv h.pairedFrame k hk).toLinearMap.baseChange ℂ := by
  rw [h.sourceHardLefschetzEquiv_linear,LinearMap.baseChange_smul,
    ←algebraMap_smul ℂ ((-1:ℝ)^(h.dimension-k))]
  simp

theorem sourceHardLefschetzBidegreeEquiv_actual_power (h : GivenHermitianJ M)
    (k : ℕ) (hk : k≤h.dimension) (p q : ℤ) (hpq : p+q=(k:ℤ))
    (x : (h.covectorHodgeStructure.toFieldPure.exteriorPower k).component p q) :
    (h.sourceHardLefschetzBidegreeEquiv k hk p q hpq x : Carrier (⋀[ℝ]^(2*h.dimension-k) M)) =
      (h.sourceHardLefschetzEquiv k hk).toLinearMap.baseChange ℂ (x : Carrier (⋀[ℝ]^k M)) := by
  rw [h.sourceHardLefschetzBidegreeEquiv_coe,h.sourceHardLefschetzEquiv_baseChange]
  rfl

end GivenHermitianJ
end CodexAIGC.MixedHodge.KahlerCovectorOperators


