import CodexAIGCSl2Representation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Lie

/-! The actual differential operators L=-y*d/dx, Lambda=-x*d/dy,
B=-x*d/dx+y*d/dy give the book's matrix sl2 representation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
open MvPolynomial
abbrev TwoVariablePolynomial := MvPolynomial (Fin 2) ℝ

def raisingDerivation : Derivation ℝ TwoVariablePolynomial TwoVariablePolynomial :=
  -(X (1:Fin 2) : TwoVariablePolynomial) • pderiv (0:Fin 2)

def loweringDerivation : Derivation ℝ TwoVariablePolynomial TwoVariablePolynomial :=
  -(X (0:Fin 2) : TwoVariablePolynomial) • pderiv (1:Fin 2)

def gradingDerivation : Derivation ℝ TwoVariablePolynomial TwoVariablePolynomial :=
  -(X (0:Fin 2) : TwoVariablePolynomial) • pderiv (0:Fin 2) +
    (X (1:Fin 2) : TwoVariablePolynomial) • pderiv (1:Fin 2)

theorem polynomialBookRelations :
    BookRelations raisingDerivation loweringDerivation gradingDerivation where
  ell_lambda := by
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i <;>
      simp [Derivation.commutator_apply,raisingDerivation,loweringDerivation,
        gradingDerivation,MvPolynomial.pderiv_X,smul_eq_mul]
  ell_b := by
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i <;>
      simp [Derivation.commutator_apply,raisingDerivation,
        gradingDerivation,MvPolynomial.pderiv_X,smul_eq_mul,two_smul]
  lambda_b := by
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i <;>
      simp [Derivation.commutator_apply,loweringDerivation,
        gradingDerivation,MvPolynomial.pderiv_X,smul_eq_mul,two_smul]

def polynomialRepresentation : RealSl2 →ₗ⁅ℝ⁆
    Derivation ℝ TwoVariablePolynomial TwoVariablePolynomial := polynomialBookRelations.toLieHom

@[simp] theorem polynomialRepresentation_ell : polynomialRepresentation ell=raisingDerivation :=
  polynomialBookRelations.toLieHom_ell

@[simp] theorem polynomialRepresentation_lambda : polynomialRepresentation lambda=loweringDerivation :=
  polynomialBookRelations.toLieHom_lambda

@[simp] theorem polynomialRepresentation_b : polynomialRepresentation b=gradingDerivation :=
  polynomialBookRelations.toLieHom_b

end CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
