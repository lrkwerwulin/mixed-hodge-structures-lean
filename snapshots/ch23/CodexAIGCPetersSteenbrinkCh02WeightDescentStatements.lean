import CodexAIGCCoefficientWeightCharacterComodule
import CodexAIGCDeligneTorusWeilRestrictionPoints

/-! The coefficient and quantifier conventions in 2.6--2.7.
The real S-action classifies a Hodge structure on the realification.
Descent of its weight action to the ORIGINAL ring is separate data.
No assertion that every multiweight structure has such descent is made.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open scoped TensorProduct

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02.WeightDescent
open ComplexDeligneTorus
variable (R : Subring ℝ) (V : Type) [AddCommGroup V] [Module R V] [Module.Finite R V]

structure CoefficientWeightDescent (H : CoefficientHodgeStructure R V) where
  grading : ℤ → Submodule R V
  internal : DirectSum.IsInternal grading
  realification : ∀ k : ℤ, (grading k).baseChange ℝ = H.realHodge.weightPart k

/-- Actual evaluation of the Laurent coordinate algebra on a real unit. -/
def evaluateWeight (r : ℝˣ) : CoefficientMultiplicativeCoordinates R →ₗ[R] ℝ where
  toFun a := a.sum (fun n c => (c : ℝ) * (r : ℝ)^n)
  map_add' := by sorry
  map_smul' := by sorry

structure WeightDescendedHodgeStructure where
  hodge : CoefficientHodgeStructure R V
  descent : CoefficientWeightDescent R V hodge

/-- A real algebraic S representation and a genuine R-Gm comodule.
Agreement is tested on the actual scalar-extended original vectors. -/
structure WeightDescendedRepresentation where
  real : RealComodule (CoefficientRealification.Carrier R V)
  weight : CoefficientMultiplicativeComodule R V
  agreement : ∀ (r : ℝˣ) (v : V),
    real.realPointAction (realScalarPoint r) (1 ⊗ₜ[R] v) =
      ((evaluateWeight R r).rTensor V) (weight.coaction v)

structure Classification where
  equivalence : WeightDescendedHodgeStructure R V ≃ WeightDescendedRepresentation R V
  real_agreement : ∀ H, (equivalence H).real = H.hodge.realificationComodule
  weight_agreement : ∀ (H : WeightDescendedHodgeStructure R V) (k : ℤ) (v : V),
    v ∈ H.descent.grading k →
      (equivalence H).weight.coaction v = coefficientWeightCharacter R k ⊗ₜ[R] v

/-- The structure-level version of 2.7 with its weight-descent datum
explicit. It keeps all torsion in the original finite R-module. -/
theorem lemma_2_7_classification : Nonempty (Classification R V) := by
  sorry

/-- Literal EXISTENCE quantifiers in 2.7. This is not the false
statement that every given multiweight Hodge structure descends over R. -/
theorem lemma_2_7_existence :
    Nonempty (CoefficientHodgeStructure R V) ↔ Nonempty (WeightDescendedRepresentation R V) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02.WeightDescent
