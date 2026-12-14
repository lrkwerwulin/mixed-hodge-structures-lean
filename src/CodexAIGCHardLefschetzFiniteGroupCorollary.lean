import CodexAIGCHardLefschetzGroupCorollary

/-! Corollary 1.25 for a finite-dimensional real module, without a norm
as input. Coordinates from an actual finite basis induce a norm on the
original additive group and real module. All hard Lefschetz powers in the
input use the nonnegative integer exponent convention. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

abbrev finiteRealNormedAddCommGroup : NormedAddCommGroup V :=
  NormedAddCommGroup.induced V (Fin (Module.finrank ℝ V) → ℝ)
    (Module.finBasis ℝ V).equivFun (Module.finBasis ℝ V).equivFun.injective

attribute [local instance] finiteRealNormedAddCommGroup

abbrev finiteRealNormedSpace : NormedSpace ℝ V :=
  NormedSpace.induced ℝ V (Fin (Module.finrank ℝ V) → ℝ) (Module.finBasis ℝ V).equivFun

attribute [local instance] finiteRealNormedSpace

abbrev finiteRealDerivativeAt (f : ℝ → V) (d : V) (t : ℝ) : Prop := HasDerivAt f d t

namespace HardLefschetzOperator
open PolynomialModel
variable {V} {D : ℤ → Submodule ℝ V} {L : Module.End ℝ V}

theorem existsUnique_finite_groupRepresentation (G : HardLefschetzOperator D L) :
    ∃! ρ : RealSl2Group →* Module.End ℝ V,
      (∀ x : V, finiteRealDerivativeAt V
        (fun t : ℝ => ρ (lowerUnipotent t) x) (L x) 0) ∧
      (∀ k : ℤ, ∀ x : D k, finiteRealDerivativeAt V
        (fun t : ℝ => ρ (cartanGroupCurve t) (x : V)) ((k : ℝ) • (x : V)) 0) :=
  G.existsUnique_groupRepresentation

end HardLefschetzOperator
end CodexAIGC.MixedHodge.Sl2Lefschetz
