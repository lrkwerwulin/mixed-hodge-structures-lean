import CodexAIGCRealHodgeDual
import CodexAIGCCoefficientHodgeNumbers
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Finsupp.Basic
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open RealComplexification
namespace RealHodgeStructure
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The actual primal component and all other components are complementary. -/
theorem component_isCompl_others (H : RealHodgeStructure V) (i : ℤ × ℤ) :
    IsCompl (H.component i) (⨆ j : ℤ × ℤ, ⨆ (_ : j ≠ i), H.component j) := by
  refine ⟨(iSupIndep_def.mp H.components_independent) i, ?_⟩
  apply codisjoint_iff.mpr
  apply top_unique
  rw [← H.internal.submodule_iSup_eq_top]
  refine iSup_le fun j => ?_
  by_cases hj : j = i
  · subst j; exact le_sup_left
  · have hjle : H.component j ≤ ⨆ k : ℤ × ℤ, ⨆ (_ : k ≠ i), H.component k :=
      le_iSup_of_le j (le_iSup_of_le hj le_rfl)
    exact hjle.trans le_sup_right

/-- Actual real dual component dimensions reverse both Hodge indices. -/
theorem dual_hodgeNumber (H : RealHodgeStructure V) (p q : ℤ) :
    H.dual.hodgeNumber p q = H.hodgeNumber (-p) (-q) := by
  let Q := H.dualOthers (p,q)
  have hc : IsCompl (H.component (-p,-q)) Q := H.component_isCompl_others (-p,-q)
  have he := (Submodule.comap_equiv_self_of_inj_of_le
    (f := RealComplexification.dualComplexificationEquiv.toLinearMap) (p := Q.dualAnnihilator)
    RealComplexification.dualComplexificationEquiv.injective (by
      rw [LinearMap.range_eq_top_of_surjective _ RealComplexification.dualComplexificationEquiv.surjective]
      exact le_top)).finrank_eq
  have hdim := Submodule.finrank_add_eq_of_isCompl hc
  have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq Q
  change Module.finrank ℂ (RealComplexification.realDualAnnihilator Q) = Module.finrank ℂ (H.component (-p,-q))
  change Module.finrank ℂ (RealComplexification.realDualAnnihilator Q) = Module.finrank ℂ Q.dualAnnihilator at he
  omega

end RealHodgeStructure

/-- Substitution of inverse Laurent variables on the genuine finite Hodge polynomial. -/
def hodgeIndexNegation : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun i := (-i.1,-i.2)
  invFun i := (-i.1,-i.2)
  left_inv i := by cases i; simp
  right_inv i := by cases i; simp

def invertHodgePolynomial (P : AddMonoidAlgebra ℤ (ℤ × ℤ)) :
    AddMonoidAlgebra ℤ (ℤ × ℤ) := Finsupp.mapDomain hodgeIndexNegation P

@[simp] theorem invertHodgePolynomial_apply (P : AddMonoidAlgebra ℤ (ℤ × ℤ)) (p q : ℤ) :
    invertHodgePolynomial P (p,q) = P (-p,-q) := by
  exact Finsupp.mapDomain_equiv_apply P (p,q)

namespace RealHodgeStructure
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Book II-5 on the actual real dual, with no rational coefficient restriction. -/
theorem dual_hodgePolynomial (H : RealHodgeStructure V) :
    H.dual.hodgePolynomial = invertHodgePolynomial H.hodgePolynomial := by
  ext i
  rcases i with ⟨p,q⟩
  rw [invertHodgePolynomial_apply, hodgePolynomial_apply, hodgePolynomial_apply, dual_hodgeNumber]
end RealHodgeStructure
end CodexAIGC.MixedHodge
