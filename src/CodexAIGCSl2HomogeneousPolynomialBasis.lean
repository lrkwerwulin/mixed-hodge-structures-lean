import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The actual degree-m subspace of real homogeneous polynomials in two
variables, with its genuine monomial basis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel

abbrev Polynomial := MvPolynomial (Fin 2) ℝ
abbrev Homogeneous (m : ℕ) := MvPolynomial.homogeneousSubmodule (Fin 2) ℝ m

def exponent (m : ℕ) (k : Fin (m+1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (m-k.val) + Finsupp.single 1 k.val

@[simp] theorem exponent_zero (m : ℕ) (k : Fin (m+1)) : exponent m k 0=m-k.val := by
  simp [exponent]

@[simp] theorem exponent_one (m : ℕ) (k : Fin (m+1)) : exponent m k 1=k.val := by
  simp [exponent]

theorem degree_eq_two (d : Fin 2 →₀ ℕ) : d.degree=d 0+d 1 := by
  simp [Finsupp.degree_eq_sum,Fin.sum_univ_two]

@[simp] theorem exponent_degree (m : ℕ) (k : Fin (m+1)) : (exponent m k).degree=m := by
  rw [degree_eq_two,exponent_zero,exponent_one]
  omega

def exponentEquiv (m : ℕ) : Fin (m+1) ≃ {d : Fin 2 →₀ ℕ // d.degree=m} where
  toFun k := ⟨exponent m k,exponent_degree m k⟩
  invFun d := ⟨d.val 1,by have hd := d.property; rw [degree_eq_two] at hd; omega⟩
  left_inv k := by apply Fin.ext; simp
  right_inv d := by
    apply Subtype.ext
    ext i
    have hd := d.property
    rw [degree_eq_two] at hd
    fin_cases i
    · simp; omega
    · simp

def coefficientEquiv (m : ℕ) : Homogeneous m ≃ₗ[ℝ]
    ({d : Fin 2 →₀ ℕ // d.degree=m} →₀ ℝ) :=
  (LinearEquiv.ofEq _ _ (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported
    (Fin 2) ℝ m)).trans
      (Finsupp.supportedEquivFinsupp (R:=ℝ) {d : Fin 2 →₀ ℕ | d.degree=m})

def monomialBasis (m : ℕ) : Module.Basis (Fin (m+1)) ℝ (Homogeneous m) :=
  (Finsupp.basisSingleOne.map (coefficientEquiv m).symm).reindex (exponentEquiv m).symm

@[simp] theorem monomialBasis_coe (m : ℕ) (k : Fin (m+1)) :
    (monomialBasis m k : Polynomial)=MvPolynomial.monomial (exponent m k) 1 := by
  simp [monomialBasis,coefficientEquiv,Module.Basis.reindex_apply,
    Module.Basis.map_apply,exponentEquiv]
  change ((Finsupp.supportedEquivFinsupp (R:=ℝ)
      {d : Fin 2 →₀ ℕ | d.degree=m}).symm
      (Finsupp.single ⟨exponent m k,exponent_degree m k⟩ (1:ℝ)) :
      (Fin 2 →₀ ℕ) →₀ ℝ)=Finsupp.single (exponent m k) 1
  exact Finsupp.supportedEquivFinsupp_symm_single _ _ _

instance homogeneousFiniteDimensional (m : ℕ) : FiniteDimensional ℝ (Homogeneous m) :=
  Module.Finite.of_basis (monomialBasis m)

theorem homogeneous_finrank (m : ℕ) : Module.finrank ℝ (Homogeneous m)=m+1 := by
  simpa using Module.finrank_eq_card_basis (monomialBasis m)

end CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
