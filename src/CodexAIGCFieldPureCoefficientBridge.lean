import CodexAIGCFieldPureHodge
import CodexAIGCCoefficientPureCriterion

/-! A fixed-weight structure over a real-embedded field gives an original
coefficient structure on exactly the same module and native complex carrier. -/
noncomputable section
namespace CodexAIGC.MixedHodge.FieldPureHodgeStructure
variable {K V : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] {k : ℤ}

def coefficientRealPure (H : FieldPureHodgeStructure K V k) :
    RealPureHodgeStructure (CoefficientRealification.Carrier K V) k where
  hodge := H.hodge.comap CoefficientRealification.complexEquiv.toLinearMap
    CoefficientRealification.complexEquiv.injective
  opposed := by
    intro p
    change IsCompl ((H.hodge.step p).comap CoefficientRealification.complexEquiv.toLinearMap)
      (RealComplexification.conjSubmodule
        ((H.hodge.step (k-p+1)).comap CoefficientRealification.complexEquiv.toLinearMap))
    rw [FieldComplexification.realConjSubmodule_comap_complexEquiv]
    exact (Submodule.orderIsoMapComap CoefficientRealification.complexEquiv).symm.isCompl_iff.mp
      (H.opposed p)

def toCoefficient (H : FieldPureHodgeStructure K V k) : CoefficientHodgeStructure K V where
  realHodge := RealHodgeStructure.ofPure H.coefficientRealPure

theorem toCoefficient_isWeight (H : FieldPureHodgeStructure K V k) :
    H.toCoefficient.IsWeight k := RealHodgeStructure.ofPure_isWeight _

@[simp] theorem toCoefficient_hodge_step (H : FieldPureHodgeStructure K V k) (p : ℤ) :
    H.toCoefficient.hodge.step p = H.hodge.step p := by
  ext x
  change CoefficientRealification.complexEquiv.symm x ∈
    (RealHodgeStructure.ofPure H.coefficientRealPure).hodge.step p ↔ _
  rw [RealHodgeStructure.ofPure_hodge_step]
  change CoefficientRealification.complexEquiv
    (CoefficientRealification.complexEquiv.symm x) ∈ H.hodge.step p ↔ _
  simp only [LinearEquiv.apply_symm_apply]

end CodexAIGC.MixedHodge.FieldPureHodgeStructure
