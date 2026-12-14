import CodexAIGCSl2HomogeneousPolynomialRepresentation
import CodexAIGCSl2StringSubmodule

/-! The actual x^m polynomial is a primitive generator. Its raising
string spans the genuine homogeneous polynomial space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
open MvPolynomial

def generator (m : ℕ) : Homogeneous m := monomialBasis m ⟨0,by omega⟩

theorem generator_ne_zero (m : ℕ) : generator m≠0 :=
  (monomialBasis m).ne_zero _

theorem generator_lowering (m : ℕ) : ⁅lambda,generator m⁆=0 := by
  apply Subtype.ext
  simp [homogeneous_lambda,loweringPolynomial_coe,generator,monomialBasis_coe,
    loweringDerivation,Derivation.smul_apply,pderiv_monomial,smul_eq_mul]

theorem generator_grading (m : ℕ) : ⁅b,generator m⁆=-(m:ℝ) • generator m := by
  rw [homogeneous_b]
  apply Subtype.ext
  change gradingDerivation (generator m:Polynomial)=-(m:ℝ) • (generator m:Polynomial)
  rw [show (generator m:Polynomial)=monomial (exponent m ⟨0,by omega⟩) 1 by
    exact monomialBasis_coe _ _]
  change -(X (0:Fin 2)) * pderiv (0:Fin 2) _ +
    X (1:Fin 2) * pderiv (1:Fin 2) _ = _
  rw [neg_mul,X_mul_pderiv_monomial,X_mul_pderiv_monomial]
  simp [← Nat.cast_smul_eq_nsmul ℝ]

def generatorPrimitive (m : ℕ) : PrimitiveWeightVector (-b) lambda (generator m) (-(m:ℝ)) :=
  bookPrimitiveVector (generator_ne_zero m) (generator_lowering m) (generator_grading m)

theorem generator_stringSpace_eq_top (m : ℕ) :
    PrimitiveWeightVector.stringSpace (f:=ell) (w:=generator m) m=⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [(generatorPrimitive m).stringSpace_finrank bookBasis_triple m rfl,homogeneous_finrank]

end CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
