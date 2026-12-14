import CodexAIGCHardLefschetzLieUniqueness
import CodexAIGCSl2PolynomialCartanDifferential

/-! A genuine SL2 group representation constructed from hard Lefschetz
data alone. Its actual lower and Cartan curve derivatives recover the
given raising operator and grading. Group uniqueness is a separate theorem. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {D : ℤ → Submodule ℝ V} {L : Module.End ℝ V}

def groupRepresentation (G : HardLefschetzOperator D L) :
    PolynomialModel.RealSl2Group →* Module.End ℝ V := by
  letI : LieRingModule RealSl2 V := LieRingModule.compLieHom V G.lieRepresentation
  letI : LieModule ℝ RealSl2 V := LieModule.compLieHom V G.lieRepresentation
  exact bookPolynomialGroupRepresentation (V := V)

theorem groupRepresentation_lower_hasDerivAt (G : HardLefschetzOperator D L) (x : V) :
    HasDerivAt (fun t : ℝ => G.groupRepresentation (PolynomialModel.lowerUnipotent t) x)
      (L x) 0 := by
  letI : LieRingModule RealSl2 V := LieRingModule.compLieHom V G.lieRepresentation
  letI : LieModule ℝ RealSl2 V := LieModule.compLieHom V G.lieRepresentation
  have h := bookPolynomialGroup_lower_hasDerivAt (V := V) x
  have hs : ⁅ell, x⁆ = L x := by
    rw [LieRingModule.compLieHom_apply, Module.End.lie_apply, G.lieRepresentation_ell]
  rw [hs] at h
  exact h

theorem groupRepresentation_cartan_hasDerivAt (G : HardLefschetzOperator D L) (x : V) :
    HasDerivAt (fun t : ℝ => G.groupRepresentation (PolynomialModel.cartanGroupCurve t) x)
      (G.cartan x) 0 := by
  letI : LieRingModule RealSl2 V := LieRingModule.compLieHom V G.lieRepresentation
  letI : LieModule ℝ RealSl2 V := LieModule.compLieHom V G.lieRepresentation
  have h := bookPolynomialGroup_cartan_hasDerivAt (V := V) x
  have hs : ⁅b, x⁆ = G.cartan x := by
    rw [LieRingModule.compLieHom_apply, Module.End.lie_apply, G.lieRepresentation_b]
  rw [hs] at h
  exact h

theorem groupRepresentation_degree_hasDerivAt (G : HardLefschetzOperator D L)
    (k : ℤ) (x : D k) :
    HasDerivAt (fun t : ℝ => G.groupRepresentation (PolynomialModel.cartanGroupCurve t) (x : V))
      ((k : ℝ) • (x : V)) 0 := by
  simpa only [G.cartan_apply_degree k x] using G.groupRepresentation_cartan_hasDerivAt (x : V)

theorem exists_groupRepresentation (G : HardLefschetzOperator D L) :
    ∃ ρ : PolynomialModel.RealSl2Group →* Module.End ℝ V,
      (∀ x : V, HasDerivAt (fun t : ℝ => ρ (PolynomialModel.lowerUnipotent t) x) (L x) 0) ∧
      (∀ k : ℤ, ∀ x : D k, HasDerivAt
        (fun t : ℝ => ρ (PolynomialModel.cartanGroupCurve t) (x : V))
        ((k : ℝ) • (x : V)) 0) :=
  ⟨G.groupRepresentation, G.groupRepresentation_lower_hasDerivAt,
    G.groupRepresentation_degree_hasDerivAt⟩

end CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator
