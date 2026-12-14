import Mathlib.Analysis.Matrix.Normed
import CodexAIGCSl2MultiplicityAmbientDifferential
import CodexAIGCHardLefschetzFiniteGroupCorollary

/-! A smooth embedded-matrix realization of Corollary 1.25 on the
original finite-dimensional real module. The smooth ambient extension and
its tangent derivatives are constructed, rather than assumed in the
hard Lefschetz data. No SL2 manifold instance is claimed here. -/
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Elementwise
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
open PolynomialModel
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
attribute [local instance] finiteRealNormedAddCommGroup finiteRealNormedSpace

theorem smoothMatrixExtension_curve_hasDerivAt
    (ρ : RealSl2Group →* Module.End ℝ V)
    (F : Matrix (Fin 2) (Fin 2) ℝ → V →L[ℝ] V)
    (hF : ContDiff ℝ ∞ F)
    (hres : ∀ g : RealSl2Group, F (g : Matrix (Fin 2) (Fin 2) ℝ) =
      Module.End.toContinuousLinearMap (𝕜 := ℝ) V (ρ g))
    (c : ℝ → RealSl2Group) (X : Matrix (Fin 2) (Fin 2) ℝ)
    (hc : MatrixDerivativeAt (fun t => (c t : Matrix (Fin 2) (Fin 2) ℝ)) X 0)
    (hc0 : c 0 = 1) (x : V) :
    HasDerivAt (fun t : ℝ => ρ (c t) x)
      (fderiv ℝ (fun A => F A x) 1 X) 0 := by
  have hpoint : ContDiff ℝ ∞ (fun A => F A x) := hF.clm_apply contDiff_const
  have hc1 : (c 0 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    simp only [hc0, Matrix.SpecialLinearGroup.coe_one]
  have hd := (hpoint.differentiable (by simp) 1).hasFDerivAt
  rw [← hc1] at hd
  have h := hd.comp_hasDerivAt 0 hc
  have he : (fun t => F (c t : Matrix (Fin 2) (Fin 2) ℝ) x) =
      (fun t => ρ (c t) x) := by
    funext t
    rw [hres]
    rfl
  simp only [Function.comp_def] at h
  rw [he] at h
  simpa only [hc1] using h

namespace HardLefschetzOperator
variable {D : ℤ → Submodule ℝ V} {L : Module.End ℝ V}

def smoothGroupCompatibility (_G : HardLefschetzOperator D L)
    (ρ : RealSl2Group →* Module.End ℝ V) : Prop :=
  ∃ F : Matrix (Fin 2) (Fin 2) ℝ → V →L[ℝ] V,
    ContDiff ℝ ∞ F ∧
    (∀ g : RealSl2Group, F (g : Matrix (Fin 2) (Fin 2) ℝ) =
      Module.End.toContinuousLinearMap (𝕜 := ℝ) V (ρ g)) ∧
    (∀ x : V, fderiv ℝ (fun A => F A x) 1 (ell : Matrix (Fin 2) (Fin 2) ℝ) = L x) ∧
    (∀ k : ℤ, ∀ x : D k,
      fderiv ℝ (fun A => F A (x : V)) 1 (b : Matrix (Fin 2) (Fin 2) ℝ) =
        (k : ℝ) • (x : V))

theorem groupRepresentation_smoothCompatibility (G : HardLefschetzOperator D L) :
    G.smoothGroupCompatibility G.groupRepresentation := by
  letI : LieRingModule RealSl2 V := LieRingModule.compLieHom V G.lieRepresentation
  letI : LieModule ℝ RealSl2 V := LieModule.compLieHom V G.lieRepresentation
  refine ⟨(fun A => Module.End.toContinuousLinearMap (𝕜 := ℝ) V
    (bookPolynomialAmbientEnd (V := V) A)), bookPolynomialAmbientEnd_operator_contDiff,
    ?_, ?_, ?_⟩
  · intro g
    exact congrArg (Module.End.toContinuousLinearMap (𝕜 := ℝ) V)
      (bookPolynomialAmbientEnd_restrict g)
  · intro x
    have h := bookPolynomialAmbientDerivative_ell (V := V) x
    rw [LieRingModule.compLieHom_apply, Module.End.lie_apply, G.lieRepresentation_ell] at h
    exact h
  · intro k x
    have h := bookPolynomialAmbientDerivative_b (V := V) (x : V)
    rw [LieRingModule.compLieHom_apply, Module.End.lie_apply, G.lieRepresentation_b,
      G.cartan_apply_degree k x] at h
    exact h

theorem existsUnique_smooth_finite_groupRepresentation (G : HardLefschetzOperator D L) :
    ∃! ρ : RealSl2Group →* Module.End ℝ V, G.smoothGroupCompatibility ρ := by
  refine ⟨G.groupRepresentation, G.groupRepresentation_smoothCompatibility, ?_⟩
  intro ρ hρ
  obtain ⟨F, hF, hres, hL, hB⟩ := hρ
  apply G.groupRepresentation_unique ρ G.groupRepresentation
  · intro x
    simpa only [hL x] using smoothMatrixExtension_curve_hasDerivAt ρ F hF hres
      lowerUnipotent (ell : Matrix (Fin 2) (Fin 2) ℝ)
      lowerUnipotent_matrix_hasDerivAt lowerUnipotent_zero x
  · exact G.groupRepresentation_lower_hasDerivAt
  · apply G.cartan_derivative_of_degreewise
    intro k x
    simpa only [hB k x] using smoothMatrixExtension_curve_hasDerivAt ρ F hF hres
      cartanGroupCurve (b : Matrix (Fin 2) (Fin 2) ℝ)
      cartanGroupCurve_matrix_hasDerivAt cartanGroupCurve_zero (x : V)
  · exact G.groupRepresentation_cartan_hasDerivAt

end HardLefschetzOperator
end CodexAIGC.MixedHodge.Sl2Lefschetz
