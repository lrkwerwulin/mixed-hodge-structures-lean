import CodexAIGCSl2PolynomialStringBasis
import Mathlib.Data.Nat.Factorial.Basic

/-! Formula (I-8) for the actual differential-operator representation.
The correct denominator is (m-a)!, for 0 ≤ a ≤ m. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
open MvPolynomial

theorem monomialBasis_coe_X_powers (m : ℕ) (j : Fin (m+1)) :
    (monomialBasis m j : Polynomial)=X (0:Fin 2)^(m-j.val)*X (1:Fin 2)^j.val := by
  rw [monomialBasis_coe,exponent,monomial_add_single,← X_pow_eq_monomial]

theorem monomialBasis_cartan (m : ℕ) (j : Fin (m+1)) :
    ⁅b,monomialBasis m j⁆=(-(m:ℝ)+2*(j.val:ℝ)) • monomialBasis m j := by
  rw [homogeneous_b]
  apply Subtype.ext
  change gradingDerivation (monomialBasis m j : Polynomial)=
    (-(m:ℝ)+2*(j.val:ℝ)) • (monomialBasis m j : Polynomial)
  rw [monomialBasis_coe]
  change -(X (0:Fin 2) : Polynomial) * pderiv (0:Fin 2) (monomial (exponent m j) 1)+
    X (1:Fin 2) * pderiv (1:Fin 2) (monomial (exponent m j) 1)=_
  rw [neg_mul,X_mul_pderiv_monomial,X_mul_pderiv_monomial]
  simp only [exponent_zero,exponent_one,← Nat.cast_smul_eq_nsmul ℝ]
  rw [Nat.cast_sub (by omega)]
  module

theorem monomialBasis_raising_succ (m : ℕ) (i : Fin m) :
    ⁅ell,monomialBasis m ⟨i.val,by omega⟩⁆ =
      -((m-i.val:ℕ):ℝ) • monomialBasis m ⟨i.val+1,by omega⟩ := by
  rw [homogeneous_ell]
  apply Subtype.ext
  rw [raisingPolynomial_coe,monomialBasis_coe]
  change -(X (1:Fin 2) : Polynomial) * pderiv (0:Fin 2)
    (monomial (exponent m ⟨i.val,by omega⟩) 1) =
      -((m-i.val:ℕ):ℝ) • (monomialBasis m ⟨i.val+1,by omega⟩ : Polynomial)
  rw [monomialBasis_coe,neg_mul,pderiv_monomial,X,monomial_mul]
  have he : Finsupp.single (1:Fin 2) 1+
      (exponent m ⟨i.val,by omega⟩-Finsupp.single (0:Fin 2) 1)=
      exponent m ⟨i.val+1,by omega⟩ := by
    ext j
    fin_cases j <;> simp [Finsupp.add_apply,Finsupp.tsub_apply] <;> omega
  rw [he,exponent_zero,one_mul,one_mul,smul_monomial]
  simp only [smul_eq_mul,mul_one,← map_neg]

theorem raising_generator_descFactorial (m a : ℕ) (ha : a≤m) :
    ((raising (V := Homogeneous m) ell)^a) (generator m)=
      ((-1:ℝ)^a*(m.descFactorial a:ℝ)) • monomialBasis m ⟨a,by omega⟩ := by
  induction a with
  | zero => simp [generator]
  | succ a ih =>
      have ha' : a≤m := by omega
      have ham : a<m := by omega
      rw [pow_succ',Module.End.mul_apply,ih ha',map_smul]
      change ((-1:ℝ)^a*(m.descFactorial a:ℝ)) •
        ⁅ell,monomialBasis m ⟨a,by omega⟩⁆ = _
      rw [monomialBasis_raising_succ m ⟨a,ham⟩,smul_smul]
      congr 1
      rw [pow_succ,Nat.descFactorial_succ,Nat.cast_mul]
      ring

theorem descFactorial_cast_eq_factorial_div (m a : ℕ) (ha : a≤m) :
    (m.descFactorial a:ℝ)=(m.factorial:ℝ)/((m-a).factorial:ℝ) := by
  have hfac : (((m-a).factorial:ℝ)*(m.descFactorial a:ℝ))=(m.factorial:ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial ha
  have hn : ((m-a).factorial:ℝ)≠0 := by exact_mod_cast (m-a).factorial_ne_zero
  exact (eq_div_iff hn).mpr (by simpa only [mul_comm] using hfac)

theorem raising_generator_factorial (m a : ℕ) (ha : a≤m) :
    ((raising (V := Homogeneous m) ell)^a) (generator m)=
      ((-1:ℝ)^a*((m.factorial:ℝ)/((m-a).factorial:ℝ))) •
        monomialBasis m ⟨a,by omega⟩ := by
  rw [raising_generator_descFactorial m a ha,descFactorial_cast_eq_factorial_div m a ha]

theorem raising_generator_factorial_polynomial (m a : ℕ) (ha : a≤m) :
    (((raising (V := Homogeneous m) ell)^a) (generator m) : Polynomial)=
      ((-1:ℝ)^a*((m.factorial:ℝ)/((m-a).factorial:ℝ))) •
        (X (0:Fin 2)^(m-a)*X (1:Fin 2)^a) := by
  have h := congrArg Subtype.val (raising_generator_factorial m a ha)
  change (((raising (V := Homogeneous m) ell)^a) (generator m) : Polynomial)=
    ((-1:ℝ)^a*((m.factorial:ℝ)/((m-a).factorial:ℝ))) •
      (monomialBasis m ⟨a,by omega⟩ : Polynomial) at h
  rw [monomialBasis_coe_X_powers] at h
  exact h

end CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel

