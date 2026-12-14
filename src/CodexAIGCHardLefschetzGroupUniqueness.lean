import CodexAIGCSl2GroupDifferentialLieHom
import CodexAIGCSl2GroupUniqueness
import CodexAIGCHardLefschetzLieUniqueness

/-! Group uniqueness with exactly the lower and Cartan infinitesimal
conditions of Corollary 1.25. The upper derivative is derived. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator
open PolynomialModel
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {D : ℤ → Submodule ℝ V} {L : Module.End ℝ V}

theorem groupRepresentation_unique (G : HardLefschetzOperator D L)
    (ρ σ : RealSl2Group →* Module.End ℝ V)
    (hρL : ∀ x : V, HasDerivAt (fun t : ℝ => ρ (lowerUnipotent t) x) (L x) 0)
    (hσL : ∀ x : V, HasDerivAt (fun t : ℝ => σ (lowerUnipotent t) x) (L x) 0)
    (hρB : ∀ x : V, HasDerivAt (fun t : ℝ => ρ (cartanGroupCurve t) x) (G.cartan x) 0)
    (hσB : ∀ x : V, HasDerivAt (fun t : ℝ => σ (cartanGroupCurve t) x) (G.cartan x) 0) :
    ρ = σ := by
  have hρ := G.lieRepresentation_unique
    (groupDifferentialLieHom ρ L G.cartan hρL hρB)
    (groupDifferentialLieHom_ell ρ L G.cartan hρL hρB)
    (fun k x => by
      rw [groupDifferentialLieHom_b]
      exact G.cartan_apply_degree k x)
  have hσ := G.lieRepresentation_unique
    (groupDifferentialLieHom σ L G.cartan hσL hσB)
    (groupDifferentialLieHom_ell σ L G.cartan hσL hσB)
    (fun k x => by
      rw [groupDifferentialLieHom_b]
      exact G.cartan_apply_degree k x)
  have hF : upperDerivativeFromLower ρ L = upperDerivativeFromLower σ L := by
    rw [← groupDifferentialLieHom_lambda ρ L G.cartan hρL hρB,
      ← groupDifferentialLieHom_lambda σ L G.cartan hσL hσB]
    exact congrArg (fun f => f lambda) (hρ.trans hσ.symm)
  apply sl2_group_representation_unique_of_unipotent_derivatives ρ σ L
    (upperDerivativeFromLower ρ L) hρL hσL
  · exact upper_hasDerivAt_of_lower ρ L hρL
  · rw [hF]
    exact upper_hasDerivAt_of_lower σ L hσL

end CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator
