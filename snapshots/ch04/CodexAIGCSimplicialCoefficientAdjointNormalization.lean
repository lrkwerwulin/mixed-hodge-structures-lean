import CodexAIGCSimplicialDualScalarMap
import CodexAIGCRingCochainCoefficient
import CodexAIGCComplexAdjunction

/-! The adjoint of the selected source-linear simplicial coefficient
morphism is the native dual scalar map with the same simplex evaluations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory HomologicalComplex

namespace CodexAIGC.SimplicialCoefficientAdjointNormalization

open MixedHodge.NativeSingularCochains MixedHodge.Comparison

variable (R S : Type) [Field R] [Field S] [Algebra R S]

theorem adjoint (K : SSet.{0}) :
    complexAdjoint (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)) (.up ℕ)
        (RingCochainCoefficient.map (algebraMap R S) K) =
      SimplicialDualScalarMap.map R S K := by
  apply HomologicalComplex.hom_ext
  intro n
  let a := ModuleCat.extendRestrictScalarsAdj (algebraMap R S)
  apply (a.homEquiv _ _).injective
  change (a.homEquiv _ _)
      ((a.homEquiv _ _).symm (RingCochainCoefficient.atDegree (algebraMap R S) K n)) =
    (a.homEquiv _ _) ((SimplicialDualScalarMap.map R S K).f n)
  rw [Equiv.apply_symm_apply]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply simplicialCochain_ext K n
  intro x
  have h := RingCochainCoefficient.atDegree_on_simplex (algebraMap R S) K n φ x
  have h' := SimplicialDualScalarMap.on_simplex R S K n x φ
  exact h.trans h'.symm

end CodexAIGC.SimplicialCoefficientAdjointNormalization

#print axioms CodexAIGC.SimplicialCoefficientAdjointNormalization.adjoint
