import Mathlib.Analysis.Matrix.Normed
import CodexAIGCSl2PolynomialMatrixSmoothness
import CodexAIGCSl2MatrixCurveDerivatives
import CodexAIGCSl2PolynomialCartanDifferential
import CodexAIGCSl2Representation

/-! The actual Frechet derivative of the smooth ambient extension, on
every trace-zero matrix tangent direction. This goes beyond specifying
only the two named one-parameter derivatives. -/
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.Elementwise
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
attribute [local instance] homogeneousNormedAddCommGroup homogeneousNormedSpace

theorem homogeneousAmbientDerivative_of_curve (m : ℕ) (p : Homogeneous m)
    (c : ℝ → RealSl2Group) (X : Matrix (Fin 2) (Fin 2) ℝ) (d : Homogeneous m)
    (hc : MatrixDerivativeAt (fun t => (c t : Matrix (Fin 2) (Fin 2) ℝ)) X 0)
    (hc0 : c 0 = 1)
    (hρ : HasDerivAt (fun t => homogeneousGroupRepresentation m (c t) p) d 0) :
    fderiv ℝ (fun A : Matrix (Fin 2) (Fin 2) ℝ => homogeneousGroupAmbientExtension m A p)
      1 X = d := by
  let f := fun A : Matrix (Fin 2) (Fin 2) ℝ => homogeneousGroupAmbientExtension m A p
  have hc1 : ((c 0 : RealSl2Group) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    simp only [hc0, Matrix.SpecialLinearGroup.coe_one]
  have hf := ((homogeneousGroupAmbientExtension_contDiff m p).differentiable (by simp) 1).hasFDerivAt
  rw [← hc1] at hf
  have h := hf.comp_hasDerivAt 0 hc
  have he : (fun t => f (c t : Matrix (Fin 2) (Fin 2) ℝ)) =
      (fun t => homogeneousGroupRepresentation m (c t) p) := by
    funext t
    exact congrArg (fun T : Module.End ℝ (Homogeneous m) => T p)
      (homogeneousGroupAmbientExtension_restrict m (c t))
  simp only [Function.comp_def] at h
  rw [he] at h
  simpa only [hc1] using h.unique hρ

theorem homogeneousAmbientDerivative_ell (m : ℕ) (p : Homogeneous m) :
    fderiv ℝ (fun A : Matrix (Fin 2) (Fin 2) ℝ => homogeneousGroupAmbientExtension m A p)
      1 (ell : Matrix (Fin 2) (Fin 2) ℝ) = raisingPolynomial m p :=
  homogeneousAmbientDerivative_of_curve m p lowerUnipotent _ _
    lowerUnipotent_matrix_hasDerivAt lowerUnipotent_zero (homogeneousGroup_lower_hasDerivAt m p)

theorem homogeneousAmbientDerivative_lambda (m : ℕ) (p : Homogeneous m) :
    fderiv ℝ (fun A : Matrix (Fin 2) (Fin 2) ℝ => homogeneousGroupAmbientExtension m A p)
      1 (lambda : Matrix (Fin 2) (Fin 2) ℝ) = loweringPolynomial m p :=
  homogeneousAmbientDerivative_of_curve m p upperUnipotent _ _
    upperUnipotent_matrix_hasDerivAt upperUnipotent_zero (homogeneousGroup_upper_hasDerivAt m p)

theorem homogeneousAmbientDerivative_b (m : ℕ) (p : Homogeneous m) :
    fderiv ℝ (fun A : Matrix (Fin 2) (Fin 2) ℝ => homogeneousGroupAmbientExtension m A p)
      1 (b : Matrix (Fin 2) (Fin 2) ℝ) = gradingPolynomial m p :=
  homogeneousAmbientDerivative_of_curve m p cartanGroupCurve _ _
    cartanGroupCurve_matrix_hasDerivAt cartanGroupCurve_zero (homogeneousGroup_cartan_hasDerivAt m p)

theorem homogeneousAmbientDerivative_lie (m : ℕ) (p : Homogeneous m) (X : RealSl2) :
    fderiv ℝ (fun A : Matrix (Fin 2) (Fin 2) ℝ => homogeneousGroupAmbientExtension m A p)
      1 (X : Matrix (Fin 2) (Fin 2) ℝ) = ⁅X, p⁆ := by
  let f : RealSl2 →ₗ[ℝ] Homogeneous m :=
    (fderiv ℝ (fun A : Matrix (Fin 2) (Fin 2) ℝ => homogeneousGroupAmbientExtension m A p) 1).toLinearMap.comp
      RealSl2.toSubmodule.subtype
  have hL : f ell = raisingPolynomial m p := homogeneousAmbientDerivative_ell m p
  have hΛ : f lambda = loweringPolynomial m p := homogeneousAmbientDerivative_lambda m p
  have hB : f b = gradingPolynomial m p := homogeneousAmbientDerivative_b m p
  change f X = ⁅X, p⁆
  rw [bookBasis_expansion X]
  simp only [map_add, map_smul, hL, hΛ, hB, add_lie, smul_lie,
    homogeneous_ell, homogeneous_lambda, homogeneous_b]

end CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
