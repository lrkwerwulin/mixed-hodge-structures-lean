import CodexAIGCOneParameterLinearODE
import CodexAIGCSl2UnipotentGeneration

/-! Actual group representations are determined by derivatives of their
actions along the two actual unipotent curves. This is a uniqueness
theorem, not an assumed Lie-to-group integration result. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
open PolynomialModel
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem sl2_group_representation_unique_of_unipotent_derivatives
    (ρ σ : RealSl2Group →* Module.End ℝ V) (A B : Module.End ℝ V)
    (hρlower : ∀ x : V, HasDerivAt (fun t : ℝ => ρ (lowerUnipotent t) x) (A x) 0)
    (hσlower : ∀ x : V, HasDerivAt (fun t : ℝ => σ (lowerUnipotent t) x) (A x) 0)
    (hρupper : ∀ x : V, HasDerivAt (fun t : ℝ => ρ (upperUnipotent t) x) (B x) 0)
    (hσupper : ∀ x : V, HasDerivAt (fun t : ℝ => σ (upperUnipotent t) x) (B x) 0) :
    ρ = σ := by
  have hl : (fun t : ℝ => ρ (lowerUnipotent t)) =
      (fun t : ℝ => σ (lowerUnipotent t)) :=
    oneParameter_action_unique_finite _ _
      (fun s t => by rw [lowerUnipotent_add, map_mul])
      (fun s t => by rw [lowerUnipotent_add, map_mul])
      (by rw [lowerUnipotent_zero, map_one])
      (by rw [lowerUnipotent_zero, map_one]) A hρlower hσlower
  have hu : (fun t : ℝ => ρ (upperUnipotent t)) =
      (fun t : ℝ => σ (upperUnipotent t)) :=
    oneParameter_action_unique_finite _ _
      (fun s t => by rw [upperUnipotent_add, map_mul])
      (fun s t => by rw [upperUnipotent_add, map_mul])
      (by rw [upperUnipotent_zero, map_one])
      (by rw [upperUnipotent_zero, map_one]) B hρupper hσupper
  exact lower_upper_generate_ext ρ σ (fun t => congrFun hl t) (fun t => congrFun hu t)

end CodexAIGC.MixedHodge.Sl2Lefschetz
