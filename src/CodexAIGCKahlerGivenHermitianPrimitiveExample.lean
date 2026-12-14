import CodexAIGCKahlerPrimitiveExampleIndices
import CodexAIGCKahlerGivenHermitianPrimitiveComparison

/-! Prepared source Example 1.29: explicit nonzero primitive (p,q)-covectors
of an actual given Hermitian space, using a pointwise unitary coframe. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
namespace GivenHermitianJ
open RealComplexification
variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
attribute [local instance] pairedFrameIndexLinearOrder

def unitaryPrimitiveExample (h : GivenHermitianJ M) (p q : ℕ)
    (hpq : p+q≤h.dimension) : ⋀[ℂ]^(p+q) (Carrier M) :=
  (polarizedFrameBasis h.pairedFrame).exteriorPower (p+q)
    (primitiveExampleIndex p q hpq)

theorem unitaryPrimitiveExample_nonzero_hodge_primitive (h : GivenHermitianJ M)
    (p q : ℕ) (hpq : p+q≤h.dimension) :
    h.unitaryPrimitiveExample p q hpq≠0 ∧
      h.unitaryPrimitiveExample p q hpq∈h.exteriorType (p+q) (p:ℤ) (q:ℤ) ∧
      (h.sourceLoweringOnDegree (p+q)).baseChange ℂ
        ((exteriorComplexificationBasisEquiv h.pairedFrame (p+q)).symm
          (h.unitaryPrimitiveExample p q hpq))=0 := by
  have hs := primitiveExample_first_injective p q hpq
  have hb := polarized_basis_nonzero_primitive_type h.pairedFrame (p+q)
    (primitiveExampleIndex p q hpq) hs
  rw [primitiveExample_hodge_count] at hb
  refine ⟨hb.1,?_,?_⟩
  · rw [h.exteriorType_on_weight (p+q) (p:ℤ) (q:ℤ) (by simp)]
    exact hb.2.1
  · exact h.sourcePrimitive_preimage_of_complexLambda_zero (p+q) _ hb.2.2

end GivenHermitianJ
end CodexAIGC.MixedHodge.KahlerCovectorOperators
