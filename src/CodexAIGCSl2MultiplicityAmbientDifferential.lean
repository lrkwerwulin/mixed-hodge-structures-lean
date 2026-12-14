import Mathlib.Analysis.Matrix.Normed
import CodexAIGCSl2MultiplicityAmbientSmoothness
import CodexAIGCSl2MatrixCurveDerivatives
import CodexAIGCSl2PolynomialCartanDifferential
import CodexAIGCSl2Representation

/-! The Frechet derivative of the genuine smooth ambient extension on
all actual trace-zero matrix directions equals the given Lie action. -/
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.Elementwise
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
open PolynomialModel
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

theorem bookPolynomialAmbientDerivative_of_curve (x : V)
    (c : ℝ → RealSl2Group) (X : Matrix (Fin 2) (Fin 2) ℝ) (d : V)
    (hc : MatrixDerivativeAt (fun t => (c t : Matrix (Fin 2) (Fin 2) ℝ)) X 0)
    (hc0 : c 0 = 1)
    (hρ : HasDerivAt (fun t => bookPolynomialGroupRepresentation (V := V) (c t) x) d 0) :
    fderiv ℝ (fun A : Matrix (Fin 2) (Fin 2) ℝ => bookPolynomialAmbientEnd (V := V) A x)
      1 X = d := by
  let f := fun A : Matrix (Fin 2) (Fin 2) ℝ => bookPolynomialAmbientEnd (V := V) A x
  have hc1 : (c 0 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    simp only [hc0, Matrix.SpecialLinearGroup.coe_one]
  have hf := ((bookPolynomialAmbientEnd_contDiff x).differentiable (by simp) 1).hasFDerivAt
  rw [← hc1] at hf
  have h := hf.comp_hasDerivAt 0 hc
  have he : (fun t => f (c t : Matrix (Fin 2) (Fin 2) ℝ)) =
      (fun t => bookPolynomialGroupRepresentation (V := V) (c t) x) := by
    funext t
    exact congrArg (fun T : Module.End ℝ V => T x) (bookPolynomialAmbientEnd_restrict (c t))
  simp only [Function.comp_def] at h
  rw [he] at h
  simpa only [hc1] using h.unique hρ

theorem bookPolynomialAmbientDerivative_ell (x : V) :
    fderiv ℝ (fun A : Matrix (Fin 2) (Fin 2) ℝ => bookPolynomialAmbientEnd (V := V) A x)
      1 (ell : Matrix (Fin 2) (Fin 2) ℝ) = ⁅ell, x⁆ :=
  bookPolynomialAmbientDerivative_of_curve x lowerUnipotent _ _
    lowerUnipotent_matrix_hasDerivAt lowerUnipotent_zero (bookPolynomialGroup_lower_hasDerivAt x)

theorem bookPolynomialAmbientDerivative_lambda (x : V) :
    fderiv ℝ (fun A : Matrix (Fin 2) (Fin 2) ℝ => bookPolynomialAmbientEnd (V := V) A x)
      1 (lambda : Matrix (Fin 2) (Fin 2) ℝ) = ⁅lambda, x⁆ :=
  bookPolynomialAmbientDerivative_of_curve x upperUnipotent _ _
    upperUnipotent_matrix_hasDerivAt upperUnipotent_zero (bookPolynomialGroup_upper_hasDerivAt x)

theorem bookPolynomialAmbientDerivative_b (x : V) :
    fderiv ℝ (fun A : Matrix (Fin 2) (Fin 2) ℝ => bookPolynomialAmbientEnd (V := V) A x)
      1 (b : Matrix (Fin 2) (Fin 2) ℝ) = ⁅b, x⁆ :=
  bookPolynomialAmbientDerivative_of_curve x cartanGroupCurve _ _
    cartanGroupCurve_matrix_hasDerivAt cartanGroupCurve_zero (bookPolynomialGroup_cartan_hasDerivAt x)

theorem bookPolynomialAmbientDerivative_lie (x : V) (X : RealSl2) :
    fderiv ℝ (fun A : Matrix (Fin 2) (Fin 2) ℝ => bookPolynomialAmbientEnd (V := V) A x)
      1 (X : Matrix (Fin 2) (Fin 2) ℝ) = ⁅X, x⁆ := by
  let f : RealSl2 →ₗ[ℝ] V :=
    (fderiv ℝ (fun A : Matrix (Fin 2) (Fin 2) ℝ => bookPolynomialAmbientEnd (V := V) A x) 1).toLinearMap.comp
      RealSl2.toSubmodule.subtype
  have hL : f ell = ⁅ell, x⁆ := bookPolynomialAmbientDerivative_ell x
  have hΛ : f lambda = ⁅lambda, x⁆ := bookPolynomialAmbientDerivative_lambda x
  have hB : f b = ⁅b, x⁆ := bookPolynomialAmbientDerivative_b x
  change f X = ⁅X, x⁆
  rw [bookBasis_expansion X]
  simp only [map_add, map_smul, hL, hΛ, hB, add_lie, smul_lie]


end CodexAIGC.MixedHodge.Sl2Lefschetz
