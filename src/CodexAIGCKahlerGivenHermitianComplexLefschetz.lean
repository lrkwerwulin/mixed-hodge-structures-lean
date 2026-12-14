import CodexAIGCKahlerGivenHermitianDecomposition
import CodexAIGCKahlerGivenHermitianCovectorPairing

/-! Pointwise complex primitive criterion and signed bidegree Lefschetz
isomorphism for actual given Hermitian data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
namespace GivenHermitianJ
open RealComplexification
variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
attribute [local instance] pairedFrameIndexLinearOrder

theorem sourceComplexPrimitive_iff_power_zero (h : GivenHermitianJ M) (k : ℕ)
    (hk : k≤h.dimension) (x : Carrier (⋀[ℝ]^k M)) :
    (h.sourceLoweringOnDegree k).baseChange ℂ x = 0 ↔
      (h.sourceRaisingPower k (h.dimension-k+1)).baseChange ℂ x = 0 := by
  rw [sourceLoweringOnDegree,LinearMap.baseChange_neg,LinearMap.neg_apply,
    neg_eq_zero,h.sourceRaisingPower_baseChange,LinearMap.smul_apply,
    smul_eq_zero_iff_right (pow_ne_zero _ (by norm_num : (-1:ℂ)≠0))]
  exact complex_primitive_iff_raising_power_zero h.pairedFrame k hk x

theorem sourceComplexRaisingPower_injective (h : GivenHermitianJ M) (k r : ℕ)
    (hk : k≤h.dimension) (hr : r≤h.dimension-k) :
    Function.Injective ((h.sourceRaisingPower k r).baseChange ℂ) :=
  Coefficient.baseChange_injective _ (h.sourceRaisingPower_injective k r hk hr)

def complexSignEquiv (V : Type*) [AddCommGroup V] [Module ℂ V] (r : ℕ) : V ≃ₗ[ℂ] V where
  toFun x := ((-1:ℂ)^r) • x
  invFun x := ((-1:ℂ)^r) • x
  left_inv x := by
    change ((-1:ℂ)^r) • (((-1:ℂ)^r) • x)=x
    rw [smul_smul,←mul_pow]; simp
  right_inv x := by
    change ((-1:ℂ)^r) • (((-1:ℂ)^r) • x)=x
    rw [smul_smul,←mul_pow]; simp
  map_add' x y := smul_add _ _ _
  map_smul' c x := by simp only [RingHom.id_apply,smul_smul]; rw [mul_comm]
def sourceHardLefschetzBidegreeEquiv (h : GivenHermitianJ M) (k : ℕ)
    (hk : k≤h.dimension) (p q : ℤ) (hpq : p+q=(k:ℤ)) :
    (h.covectorHodgeStructure.toFieldPure.exteriorPower k).component p q ≃ₗ[ℂ]
      (h.covectorHodgeStructure.toFieldPure.exteriorPower (2*h.dimension-k)).component
        ((h.dimension:ℤ)-q) ((h.dimension:ℤ)-p) :=
  (frameHardLefschetzBidegreeEquiv h.pairedFrame k hk p q hpq).trans
    (complexSignEquiv _ (h.dimension-k))

theorem sourceHardLefschetzBidegreeEquiv_coe (h : GivenHermitianJ M) (k : ℕ)
    (hk : k≤h.dimension) (p q : ℤ) (hpq : p+q=(k:ℤ))
    (x : (h.covectorHodgeStructure.toFieldPure.exteriorPower k).component p q) :
    (h.sourceHardLefschetzBidegreeEquiv k hk p q hpq x : Carrier (⋀[ℝ]^(2*h.dimension-k) M)) =
      ((-1:ℂ)^(h.dimension-k)) •
        ((frameHardLefschetzEquiv h.pairedFrame k hk).toLinearMap.baseChange ℂ
          (x : Carrier (⋀[ℝ]^k M))) := by
  simp only [sourceHardLefschetzBidegreeEquiv,LinearEquiv.trans_apply]
  change ((-1:ℂ)^(h.dimension-k)) •
    (frameHardLefschetzBidegreeEquiv h.pairedFrame k hk p q hpq x : Carrier (⋀[ℝ]^(2*h.dimension-k) M)) = _
  rw [frameHardLefschetzBidegreeEquiv_coe]

theorem tangent_sourceOmega_agrees (h : GivenHermitianJ M) :
    h.covectorData.sourceOmega=h.covector_sourceOmega := rfl

theorem tangent_sourceOmega_pairing (h : GivenHermitianJ M) (v w : M) :
    exteriorPower.pairingDual ℝ M 2 h.covectorData.sourceOmega
      (exteriorPower.ιMulti ℝ 2 ![v,w])=h.metric (h.complexStructure v) w :=
  h.covector_sourceOmega_pairing v w

end GivenHermitianJ
end CodexAIGC.MixedHodge.KahlerCovectorOperators




