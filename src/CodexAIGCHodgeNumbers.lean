import CodexAIGCPureDecomposition
import CodexAIGCMixedHodge
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Actual Hodge component dimensions and their finite Laurent polynomial. -/

noncomputable section

namespace CodexAIGC.MixedHodge

open Complexification

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {k : ℤ}

namespace PureHodgeStructure

def hodgeNumber (H : PureHodgeStructure V k) (p q : ℤ) : ℕ :=
  Module.finrank ℂ (H.component p q)

@[simp] theorem hodgeNumber_off_weight (H : PureHodgeStructure V k) (p q : ℤ)
    (h : p + q ≠ k) : H.hodgeNumber p q = 0 := by
  simp [hodgeNumber, H.component_off_weight p q h]

/-- Conjugation restricted to actual components is conjugate semilinear. -/
def conjugateComponentEquiv (H : PureHodgeStructure V k) (p q : ℤ) :
    H.component p q ≃ₛₗ[starRingEnd ℂ] H.component q p where
  toFun x := ⟨conj x, by
    rw [← H.conj_component p q, mem_conjSubmodule]
    simp [x.property]⟩
  invFun x := ⟨conj x, by
    rw [← H.conj_component q p, mem_conjSubmodule]
    simp [x.property]⟩
  left_inv x := by
    apply Subtype.ext
    exact conj_conj (x : Carrier V)
  right_inv x := by
    apply Subtype.ext
    exact conj_conj (x : Carrier V)
  map_add' x y := by
    apply Subtype.ext
    exact conj.map_add (x : Carrier V) (y : Carrier V)
  map_smul' r x := by
    apply Subtype.ext
    exact conj_smul r (x : Carrier V)

/-- Hodge symmetry follows from actual conjugation; it is not stored as number data. -/
theorem hodgeNumber_symmetry (H : PureHodgeStructure V k) (p q : ℤ) :
    H.hodgeNumber p q = H.hodgeNumber q p := by
  let e := H.conjugateComponentEquiv p q
  have hr := rank_eq_of_equiv_equiv (starRingEnd ℂ) e.toAddEquiv
    (by
      constructor
      · intro z w h
        simpa using congrArg (star : ℂ → ℂ) h
      · intro z
        exact ⟨star z, star_star z⟩) (fun r x => e.map_smulₛₗ r x)
  exact congrArg Cardinal.toNat hr

/-- A concrete bivariate Laurent polynomial: integer exponents and integer coefficients. -/
def hodgePolynomial (H : PureHodgeStructure V k) : AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  ∑ p ∈ H.components_finite_support.toFinset,
    AddMonoidAlgebra.single (p, k - p) (H.hodgeNumber p (k - p) : ℤ)

end PureHodgeStructure

/-- The Tate component is the whole rational line exactly at `(-m,-m)`. -/
theorem rationalTate_component (m p q : ℤ) :
    (rationalTate m).component p q =
      if p = -m ∧ q = -m then ⊤ else ⊥ := by
  by_cases hw : p + q = -2 * m
  · rw [(rationalTate m).component_on_weight p q hw]
    by_cases hp : p ≤ -m
    · by_cases hq : q ≤ -m
      · have hp' : p = -m := by omega
        have hq' : q = -m := by omega
        simp [hp', hq']
      · have hne : ¬ (p = -m ∧ q = -m) := by omega
        simp [rationalTate_hodge_step, hp, hq, hne]
    · have hne : ¬ (p = -m ∧ q = -m) := by omega
      simp [rationalTate_hodge_step, hp, hne]
  · have hne : ¬ (p = -m ∧ q = -m) := by omega
    rw [(rationalTate m).component_off_weight p q hw]
    simp [hne]

theorem rationalTate_hodgeNumber (m p q : ℤ) :
    (rationalTate m).hodgeNumber p q = if p = -m ∧ q = -m then 1 else 0 := by
  have hr : Module.finrank ℂ (Carrier ℚ) = 1 :=
    (Module.finrank_baseChange (R := ℂ) (S := ℚ) (M' := ℚ)).trans
      (CommSemiring.finrank_self ℚ)
  by_cases h : p = -m ∧ q = -m
  · have hs : (rationalTate m).component p q = ⊤ := by
      rw [rationalTate_component, if_pos h]
    have he := (LinearEquiv.ofEq _ _ hs).finrank_eq
    simpa only [PureHodgeStructure.hodgeNumber, if_pos h] using
      he.trans ((finrank_top ℂ (Carrier ℚ)).trans hr)
  · have hs : (rationalTate m).component p q = ⊥ := by
      rw [rationalTate_component, if_neg h]
    have he := (LinearEquiv.ofEq _ _ hs).finrank_eq
    simpa only [PureHodgeStructure.hodgeNumber, if_neg h] using
      he.trans (by simp : Module.finrank ℂ (⊥ : Submodule ℂ (Carrier ℚ)) = 0)

namespace MixedHodgeStructure

/-- Dimensions of the Hodge components of the actual weight graded piece. -/
def hodgeNumber (H : MixedHodgeStructure V) (p q : ℤ) : ℕ :=
  (H.graded (p + q)).hodgeNumber p q

theorem hodgeNumber_symmetry (H : MixedHodgeStructure V) (p q : ℤ) :
    H.hodgeNumber p q = H.hodgeNumber q p := by
  unfold hodgeNumber
  have hsym := (H.graded (p + q)).hodgeNumber_symmetry p q
  have heq : (fun n : ℤ => (H.graded n).hodgeNumber q p) (q + p) =
      (fun n : ℤ => (H.graded n).hodgeNumber q p) (p + q) :=
    congrArg (fun n : ℤ => (H.graded n).hodgeNumber q p) (add_comm q p)
  exact hsym.trans heq.symm

end MixedHodgeStructure

end CodexAIGC.MixedHodge
