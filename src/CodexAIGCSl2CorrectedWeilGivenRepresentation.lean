import CodexAIGCSl2GroupIntegrationUniqueness
import CodexAIGCSl2CorrectedWeilPrimitiveFormula

/-! The corrected source formula for an arbitrary actual SL2 group
representation, not only the chosen polynomial integration. Only the
source's lower and Cartan infinitesimal agreement is required. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

theorem correctedWeil_primitive_givenRepresentation
    (ρ : PolynomialModel.RealSl2Group →* Module.End ℝ V)
    (hL : ∀ x : V, HasDerivAt (fun t : ℝ => ρ (PolynomialModel.lowerUnipotent t) x) ⁅ell,x⁆ 0)
    (hB : ∀ x : V, HasDerivAt (fun t : ℝ => ρ (PolynomialModel.cartanGroupCurve t) x) ⁅b,x⁆ 0)
    (m : ℕ) (v : bookPrimitiveWeightSpace (V := V) m) (j : Fin (m+1)) :
    ρ PolynomialModel.sourceWeilGroupElement (((raising (V := V) ell)^j.val) (v : V)) =
      ((-1 : ℝ)^(m-j.val) * ((j.val.factorial : ℝ) / ((m-j.val).factorial : ℝ))) •
        (((raising (V := V) ell)^(m-j.val)) (v : V)) := by
  rw [bookPolynomialGroupRepresentation_unique ρ hL hB]
  exact bookPolynomialGroup_sourceWeil_primitive m v j

end CodexAIGC.MixedHodge.Sl2Lefschetz
