import CodexAIGCSl2SourceWeilAction

/-! A source-facing degree-one test of the printed sign in Corollary 1.26.
This is prepared proof code, not a replacement for a verified source audit. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
open MvPolynomial

theorem sourceWeil_degree_one_generator :
    (homogeneousGroupRepresentation 1 sourceWeilGroupElement (generator 1) : Polynomial) =
      X (1 : Fin 2) := by
  change polynomialGroupRepresentation sourceWeilGroupElement (generator 1 : Polynomial) = _
  have h : (generator 1 : Polynomial) = X (0 : Fin 2) := by
    change (monomialBasis 1 0 : Polynomial) = X (0 : Fin 2)
    rw [monomialBasis_coe_X_powers]
    simp
  rw [h, polynomialGroup_sourceWeil_X_zero]

theorem printed_sourceWeil_primitive_formula_fails :
    homogeneousGroupRepresentation 1 sourceWeilGroupElement (generator 1) ≠
      raising ell (generator 1) := by
  intro h
  have hp := congrArg Subtype.val h
  rw [sourceWeil_degree_one_generator] at hp
  have hr : (raising (V := Homogeneous 1) ell (generator 1) : Polynomial) = -X (1 : Fin 2) := by
    simpa using raising_generator_factorial_polynomial 1 1 (by omega)
  rw [hr] at hp
  have hc := congrArg (MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 1)) hp
  norm_num [X] at hc

end CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
