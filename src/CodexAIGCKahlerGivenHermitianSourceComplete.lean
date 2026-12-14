import CodexAIGCKahlerGivenHermitianActualPowers

/-! Complete pointwise source convention on actual finite Hermitian covectors.
This file closes the metric-adjoint interpretation in low degrees and records
that the complex bidegree isomorphism is the actual signed power map. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
namespace GivenHermitianJ
open RealComplexification
variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
attribute [local instance] pairedFrameIndexLinearOrder

theorem real_finrank_eq_two_dimension (h : GivenHermitianJ M) :
    Module.finrank ℝ M=2*h.dimension := by
  rw [Module.finrank_eq_card_basis h.pairedFrame]
  simp [Nat.mul_comm]

theorem sourceLoweringOnDegree_low_eq_zero (h : GivenHermitianJ M) (k : ℕ)
    (hk : k<2) : h.sourceLoweringOnDegree k=0 := by
  apply LinearMap.ext
  intro x
  have hx : x∈h.sourcePrimitive k := by
    rw [h.sourcePrimitive_eq_frame,primitiveDegreeInDegree_low_eq_top h.pairedFrame k hk]
    exact Submodule.mem_top
  exact hx

theorem sourceComplexExteriorBidegreeEquiv_actual_power (h : GivenHermitianJ M)
    (k : ℕ) (hk : k≤h.dimension) (p q : ℤ) (hpq : p+q=(k:ℤ))
    (x : h.exteriorType k p q) :
    (h.sourceComplexExteriorBidegreeEquiv k hk p q hpq x :
      ⋀[ℂ]^(2*h.dimension-k) (Carrier M)) =
      exteriorComplexificationBasisEquiv h.pairedFrame (2*h.dimension-k)
        ((h.sourceHardLefschetzEquiv k hk).toLinearMap.baseChange ℂ
          ((exteriorComplexificationBasisEquiv h.pairedFrame k).symm
            (x : ⋀[ℂ]^k (Carrier M)))) := by
  let e := Submodule.equivMapOfInjective
    (exteriorComplexificationBasisEquiv h.pairedFrame k).toLinearMap
    (exteriorComplexificationBasisEquiv h.pairedFrame k).injective
    ((h.covectorHodgeStructure.toFieldPure.exteriorPower k).component p q)
  let x0 := e.symm x
  have hx0 : exteriorComplexificationBasisEquiv h.pairedFrame k
      (x0 : Carrier (⋀[ℝ]^k M))=(x : ⋀[ℂ]^k (Carrier M)) := by
    exact congrArg Subtype.val (e.apply_symm_apply x)
  have hx1 : (x0 : Carrier (⋀[ℝ]^k M))=
      (exteriorComplexificationBasisEquiv h.pairedFrame k).symm (x : ⋀[ℂ]^k (Carrier M)) := by
    apply (exteriorComplexificationBasisEquiv h.pairedFrame k).injective
    rw [(exteriorComplexificationBasisEquiv h.pairedFrame k).apply_symm_apply]
    exact hx0
  change exteriorComplexificationBasisEquiv h.pairedFrame (2*h.dimension-k)
    (h.sourceHardLefschetzBidegreeEquiv k hk p q hpq x0 : Carrier (⋀[ℝ]^(2*h.dimension-k) M))=_
  rw [h.sourceHardLefschetzBidegreeEquiv_actual_power,hx1]

end GivenHermitianJ
end CodexAIGC.MixedHodge.KahlerCovectorOperators

