import CodexAIGCSl2HomogeneousPolynomialOperators

/-! The genuine homogeneous polynomial representation of the actual
real matrix sl2, with the book's differential operators. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem homogeneousBookRelations (m : ℕ) :
    BookRelations (raisingPolynomial m) (loweringPolynomial m) (gradingPolynomial m) where
  ell_lambda := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    change raisingDerivation (loweringDerivation (p:Polynomial))-
      loweringDerivation (raisingDerivation (p:Polynomial))=gradingDerivation (p:Polynomial)
    exact congrArg (fun D : Derivation ℝ Polynomial Polynomial => D (p:Polynomial))
      polynomialBookRelations.ell_lambda
  ell_b := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    change raisingDerivation (gradingDerivation (p:Polynomial))-
      gradingDerivation (raisingDerivation (p:Polynomial))=-(2 • raisingDerivation (p:Polynomial))
    exact congrArg (fun D : Derivation ℝ Polynomial Polynomial => D (p:Polynomial))
      polynomialBookRelations.ell_b
  lambda_b := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    change loweringDerivation (gradingDerivation (p:Polynomial))-
      gradingDerivation (loweringDerivation (p:Polynomial))=2 • loweringDerivation (p:Polynomial)
    exact congrArg (fun D : Derivation ℝ Polynomial Polynomial => D (p:Polynomial))
      polynomialBookRelations.lambda_b

def homogeneousRepresentation (m : ℕ) : RealSl2 →ₗ⁅ℝ⁆ Module.End ℝ (Homogeneous m) :=
  (homogeneousBookRelations m).toLieHom

instance homogeneousLieRingModule (m : ℕ) : LieRingModule RealSl2 (Homogeneous m) :=
  LieRingModule.compLieHom (Homogeneous m) (homogeneousRepresentation m)

instance homogeneousLieModule (m : ℕ) : LieModule ℝ RealSl2 (Homogeneous m) :=
  LieModule.compLieHom (Homogeneous m) (homogeneousRepresentation m)

@[simp] theorem homogeneous_ell (m : ℕ) (p : Homogeneous m) :
    ⁅ell,p⁆=raisingPolynomial m p := by
  change homogeneousRepresentation m ell p=raisingPolynomial m p
  rw [homogeneousRepresentation,BookRelations.toLieHom_ell]

@[simp] theorem homogeneous_lambda (m : ℕ) (p : Homogeneous m) :
    ⁅lambda,p⁆=loweringPolynomial m p := by
  change homogeneousRepresentation m lambda p=loweringPolynomial m p
  rw [homogeneousRepresentation,BookRelations.toLieHom_lambda]

@[simp] theorem homogeneous_b (m : ℕ) (p : Homogeneous m) :
    ⁅b,p⁆=gradingPolynomial m p := by
  change homogeneousRepresentation m b p=gradingPolynomial m p
  rw [homogeneousRepresentation,BookRelations.toLieHom_b]

end CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
