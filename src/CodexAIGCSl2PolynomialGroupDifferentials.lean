import CodexAIGCSl2PolynomialUnipotents
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Actual real derivatives of the polynomial group action after evaluation
at any real point. The raising and lowering signs are checked on genuine
unipotent matrices. No Lie-to-group integration theorem is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
open MvPolynomial

/-- Real derivatives with the canonical normed-space module dictionary. -/
abbrev RealDerivativeAt (f : ℝ → ℝ) (d x : ℝ) : Prop :=
  @HasDerivAt ℝ inferInstance ℝ Real.normedAddCommGroup.toAddCommGroup
    NormedField.toNormedSpace.toModule inferInstance inferInstance f d x

theorem polynomialGroup_curve_hasDerivAt_eval
    (g : ℝ → RealSl2Group) (hg : g 0 = 1)
    (D : Derivation ℝ Polynomial Polynomial) (z : Fin 2 → ℝ)
    (hX : ∀ i : Fin 2,
      RealDerivativeAt (fun t : ℝ => MvPolynomial.aeval z
        (polynomialGroupRepresentation (g t) (X i)))
        (MvPolynomial.aeval z (D (X i))) 0) (p : Polynomial) :
    RealDerivativeAt (fun t : ℝ => MvPolynomial.aeval z
      (polynomialGroupRepresentation (g t) p)) (MvPolynomial.aeval z (D p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hD : D (C r) = 0 := D.map_algebraMap r
    simpa [hD] using (hasDerivAt_const (0 : ℝ) r)
  | add p q hp hq =>
    convert hp.add hq using 1
    · ext t
      simp only [map_add, Pi.add_apply]
    · simp only [map_add]
  | mul_X p i hp =>
    convert hp.mul (hX i) using 1
    · ext t
      simp only [map_mul, Pi.mul_apply]
    · simp only [hg, MonoidHom.map_one, AlgHom.one_apply,
        Derivation.leibniz, map_add, map_mul, smul_eq_mul]
      ring

theorem polynomialGroup_lower_hasDerivAt_eval (p : Polynomial) (z : Fin 2 → ℝ) :
    RealDerivativeAt (fun t : ℝ => MvPolynomial.aeval z
      (polynomialGroupRepresentation (lowerUnipotent t) p))
      (MvPolynomial.aeval z (raisingDerivation p)) 0 := by
  apply polynomialGroup_curve_hasDerivAt_eval lowerUnipotent lowerUnipotent_zero
    raisingDerivation z
  intro i
  fin_cases i
  · convert (hasDerivAt_const (0 : ℝ) (z 0)).sub
        ((hasDerivAt_id (0 : ℝ)).mul_const (z 1)) using 1
    · ext t
      change MvPolynomial.aeval z
        (polynomialGroupRepresentation (lowerUnipotent t) (X (0 : Fin 2))) = z 0 - t * z 1
      simp
    · simp [raisingDerivation, MvPolynomial.pderiv_X, smul_eq_mul]
  · simpa [RealDerivativeAt, raisingDerivation, MvPolynomial.pderiv_X, smul_eq_mul] using
      (hasDerivAt_const (0 : ℝ) (z 1))

theorem polynomialGroup_upper_hasDerivAt_eval (p : Polynomial) (z : Fin 2 → ℝ) :
    RealDerivativeAt (fun t : ℝ => MvPolynomial.aeval z
      (polynomialGroupRepresentation (upperUnipotent t) p))
      (MvPolynomial.aeval z (loweringDerivation p)) 0 := by
  apply polynomialGroup_curve_hasDerivAt_eval upperUnipotent upperUnipotent_zero
    loweringDerivation z
  intro i
  fin_cases i
  · simpa [RealDerivativeAt, loweringDerivation, MvPolynomial.pderiv_X, smul_eq_mul] using
      (hasDerivAt_const (0 : ℝ) (z 0))
  · convert (hasDerivAt_const (0 : ℝ) (z 1)).sub
        ((hasDerivAt_id (0 : ℝ)).mul_const (z 0)) using 1
    · ext t
      change MvPolynomial.aeval z
        (polynomialGroupRepresentation (upperUnipotent t) (X (1 : Fin 2))) = z 1 - t * z 0
      simp
    · simp [loweringDerivation, MvPolynomial.pderiv_X, smul_eq_mul]

end CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
