import CodexAIGCFieldHodgeAdditivity
import CodexAIGCRationalizedMixedSubquotients

/-! Actual Hodge numbers and Euler polynomials for retained coefficient
modules. Additivity follows from true flat coefficient extension. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
variable {R : Subring ℝ} {K : Type*} [Field K] [Algebra R K] [Algebra K ℝ]
  [IsScalarTower R K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  {e : K ≃ₐ[R] R ⊗[ℤ] ℚ}
  {V U T : Type*}
  [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  [AddCommGroup T] [Module R T] [Module.Finite R T]

namespace RationalizedCoefficientMixedHodgeStructure

def hodgeNumber (H : RationalizedCoefficientMixedHodgeStructure R K e V) (p q : ℤ) : ℕ :=
  H.fieldHodge.hodgeNumber p q

def hodgeEulerPolynomial (H : RationalizedCoefficientMixedHodgeStructure R K e V) :
    AddMonoidAlgebra ℤ (ℤ × ℤ) := H.fieldHodge.hodgeEulerPolynomial

omit [IsScalarTower R K ℝ] in
theorem hodgeNumber_symmetry (H : RationalizedCoefficientMixedHodgeStructure R K e V)
    (p q : ℤ) : H.hodgeNumber p q=H.hodgeNumber q p :=
  H.fieldHodge.hodgeNumber_symmetry p q

omit [IsScalarTower R K ℝ] in
theorem hodgeNumber_eq_graded_finrank (H : RationalizedCoefficientMixedHodgeStructure R K e V)
    (p q : ℤ) : H.hodgeNumber p q=Module.finrank ℂ
      (GradedQuotient ((inducedFieldGradedHodge H.weight H.fieldHodge.hodge (p+q)).step p)
        ((inducedFieldGradedHodge H.weight H.fieldHodge.hodge (p+q)).step (p+1))) :=
  H.fieldHodge.hodgeNumber_eq_graded_finrank p q

omit [IsScalarTower R K ℝ] in
theorem hodgeEulerPolynomial_apply (H : RationalizedCoefficientMixedHodgeStructure R K e V)
    (p q : ℤ) : H.hodgeEulerPolynomial (p,q)=(H.hodgeNumber p q : ℤ) :=
  H.fieldHodge.hodgeEulerPolynomial_apply p q

end RationalizedCoefficientMixedHodgeStructure

namespace RationalizedCoefficientMixedHodgeMorphism
variable [IsScalarTower R K ℂ]
  {H : RationalizedCoefficientMixedHodgeStructure R K e V}
  {G : RationalizedCoefficientMixedHodgeStructure R K e U}
  {J : RationalizedCoefficientMixedHodgeStructure R K e T}

omit [IsScalarTower R K ℂ] in
theorem hodgeNumber_additive (f : RationalizedCoefficientMixedHodgeMorphism H G)
    (g : RationalizedCoefficientMixedHodgeMorphism G J) (he : Function.Exact f.linear g.linear)
    (hi : Function.Injective f.linear) (hs : Function.Surjective g.linear) (p q : ℤ) :
    G.hodgeNumber p q=H.hodgeNumber p q+J.hodgeNumber p q :=
  f.fieldMorphism.hodgeNumber_additive g.fieldMorphism
    (Coefficient.baseChange_exact (K:=K) he) (Coefficient.baseChange_injective f.linear hi)
    (LinearMap.lTensor_surjective K hs) p q

omit [IsScalarTower R K ℂ] in
theorem hodgeEulerPolynomial_additive (f : RationalizedCoefficientMixedHodgeMorphism H G)
    (g : RationalizedCoefficientMixedHodgeMorphism G J) (he : Function.Exact f.linear g.linear)
    (hi : Function.Injective f.linear) (hs : Function.Surjective g.linear) :
    G.hodgeEulerPolynomial=H.hodgeEulerPolynomial+J.hodgeEulerPolynomial :=
  f.fieldMorphism.hodgeEulerPolynomial_additive g.fieldMorphism
    (Coefficient.baseChange_exact (K:=K) he) (Coefficient.baseChange_injective f.linear hi)
    (LinearMap.lTensor_surjective K hs)

end RationalizedCoefficientMixedHodgeMorphism
end CodexAIGC.MixedHodge
