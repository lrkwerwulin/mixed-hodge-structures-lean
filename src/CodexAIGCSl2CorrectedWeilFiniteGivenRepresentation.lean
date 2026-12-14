import CodexAIGCSl2CorrectedWeilGivenRepresentation
import CodexAIGCHardLefschetzFiniteGroupCorollary

/-! The corrected source Weil formula on the original finite real module.
The norm used to express derivatives is induced from its actual finite basis;
no norm is an additional input to the representation theorem. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]
attribute [local instance] finiteRealNormedAddCommGroup finiteRealNormedSpace

theorem correctedWeil_primitive_finite_givenRepresentation
    (ρ : PolynomialModel.RealSl2Group →* Module.End ℝ V)
    (hL : ∀ x : V, finiteRealDerivativeAt V
      (fun t : ℝ => ρ (PolynomialModel.lowerUnipotent t) x) ⁅ell, x⁆ 0)
    (hB : ∀ x : V, finiteRealDerivativeAt V
      (fun t : ℝ => ρ (PolynomialModel.cartanGroupCurve t) x) ⁅b, x⁆ 0)
    (m : ℕ) (v : bookPrimitiveWeightSpace (V := V) m) (j : Fin (m + 1)) :
    ρ PolynomialModel.sourceWeilGroupElement (((raising (V := V) ell)^j.val) (v : V)) =
      ((-1 : ℝ)^(m - j.val) * ((j.val.factorial : ℝ) / ((m - j.val).factorial : ℝ))) •
        (((raising (V := V) ell)^(m - j.val)) (v : V)) :=
  correctedWeil_primitive_givenRepresentation ρ hL hB m v j

end CodexAIGC.MixedHodge.Sl2Lefschetz
