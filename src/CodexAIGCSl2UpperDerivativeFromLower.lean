import CodexAIGCSl2DifferentialMatrixIdentities
import CodexAIGCOneParameterLinearODE
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The upper-unipotent derivative is derived from the lower derivative
by actual Weyl conjugation. It is not an extra regularity assumption. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
open PolynomialModel
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def upperDerivativeFromLower (ρ : RealSl2Group →* Module.End ℝ V)
    (E : Module.End ℝ V) : Module.End ℝ V :=
  -(ρ weylGroupElement * E * ρ weylGroupElement⁻¹)

theorem upper_hasDerivAt_of_lower (ρ : RealSl2Group →* Module.End ℝ V)
    (E : Module.End ℝ V)
    (hE : ∀ x : V, HasDerivAt (fun t : ℝ => ρ (lowerUnipotent t) x) (E x) 0)
    (x : V) : HasDerivAt (fun t : ℝ => ρ (upperUnipotent t) x)
      (upperDerivativeFromLower ρ E x) 0 := by
  let W : V →L[ℝ] V := LinearMap.toContinuousLinearMap (ρ weylGroupElement)
  let y : V := ρ weylGroupElement⁻¹ x
  have hl : HasDerivAt (fun t : ℝ => ρ (lowerUnipotent t) y) (E y) (-0) := by
    simpa using hE y
  have hn : HasDerivAt (fun t : ℝ => ρ (lowerUnipotent (-t)) y) (-(E y)) 0 := by
    simpa only [Function.comp_def, neg_one_smul] using hl.scomp 0 (hasDerivAt_neg' (0 : ℝ))
  have hw := W.hasFDerivAt.comp_hasDerivAt 0 hn
  have he : (fun t : ℝ => ρ (upperUnipotent t) x) =
      (fun t : ℝ => W (ρ (lowerUnipotent (-t)) y)) := by
    funext t
    rw [upperUnipotent_weyl_conjugate, map_mul, map_mul]
    rfl
  rw [he]
  simpa only [Function.comp_def, map_neg, upperDerivativeFromLower,
    LinearMap.neg_apply, Module.End.mul_apply, W, y,
    LinearMap.coe_toContinuousLinearMap'] using hw

end CodexAIGC.MixedHodge.Sl2Lefschetz
