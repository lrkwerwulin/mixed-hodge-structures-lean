import CodexAIGCSec02ResidueLowerWeight
import CodexAIGCAnalyticAlternatingPullback
import CodexAIGCCoordinatePoleIdentity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.Sec02ResidueLowerWeight

open ComplexAnalysis CoordinatePoleIdentity
open StacksLogLocalGenerationProbe (branches)

private theorem wedge_pullback {X : AnalyticManifold} {p q : ℕ} (a : Alt X p) (b : Alt X q)
    (L : Coordinates X →L[ℂ] Coordinates X) :
    (localWedge X a b).compContinuousLinearMap L =
      localWedge X (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) := by
  ext v
  change localWedge X a b (fun i => L (v i)) =
    localWedge X (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) v
  rw [localWedge_apply, localWedge_apply] <;> rfl

private theorem normalized_dlog {X : AnalyticManifold}
    {D : SimpleNormalCrossingDivisor X} {x : X.space} (c : AdaptedChart D.component x) (i : Fin c.branches)
    (z : Coordinates X) (hz : product (branches c) z ≠ 0) :
    (dlogCoordinate X (Fin.castLE c.branches_le i) z).compContinuousLinearMap
      (logCoordinateScaling (branches c) z) =
      dlogCoordinate X (Fin.castLE c.branches_le i) (fun _ => 1) := by
  let k := Fin.castLE c.branches_le i
  have hk : k ∈ branches c := by
    unfold branches
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hne : z k ≠ 0 := Finset.prod_ne_zero_iff.mp hz k hk
  ext v
  change (z k)⁻¹ * logCoordinateScaling (branches c) z (v 0) k = (1 : ℂ)⁻¹ * v 0 k
  rw [logCoordinateScaling_apply, if_pos hk, ← mul_assoc, inv_mul_cancel₀ hne, inv_one]

/-- On the complement of the coordinate divisor, the normalized expression is
the original local wedge expression evaluated on the scaled vectors. -/
theorem normalizedExpression_eq_pullback {X : AnalyticManifold}
    {D : SimpleNormalCrossingDivisor X} {x : X.space} {c : AdaptedChart D.component x} {V : Set X.space}
    {p m : ℕ} (e : LocalLogExpression c V p m) (z : Coordinates X)
    (hz : product (branches c) z ≠ 0) :
    normalizedExpression e z =
      (e.evaluate z).compContinuousLinearMap (logCoordinateScaling (branches c) z) := by
  induction e with
  | ordinary p a => rfl
  | add a b ha hb =>
    simp only [normalizedExpression, LocalLogExpression.evaluate, ha, hb]
    ext v
    rfl
  | scale r a ha =>
    simp only [normalizedExpression, LocalLogExpression.evaluate, ha]
    ext v
    rfl
  | logFactor i a ha =>
    simp only [normalizedExpression, LocalLogExpression.evaluate]
    rw [wedge_pullback, ← ha, normalized_dlog c i z hz]
  | increase a ha => exact ha

theorem localWedge_eq {X : AnalyticManifold} {p q : ℕ} (a : Alt X p) (b : Alt X q) :
    localWedge X a b = ComplexAlternatingWedge.wedge a b := by
  ext v
  simp only [localWedge_apply, wedgeValue, ComplexAlternatingWedge.wedge_apply]

/-- The normalized expression extends holomorphically across the coordinate
divisor wherever its original regular coefficients are holomorphic. -/
theorem normalizedExpression_analytic {X : AnalyticManifold}
    {D : SimpleNormalCrossingDivisor X} {x : X.space} {c : AdaptedChart D.component x} {V : Set X.space}
    {p m : ℕ} (e : LocalLogExpression c V p m) {z : Coordinates X}
    (hz : z ∈ chartDomain X V c.chart) :
    AnalyticAt ℂ (normalizedExpression e) z := by
  induction e with
  | ordinary p a =>
    exact AnalyticAlternatingPullback.analyticAt p
      (a.property.2 c.chart z hz) (logCoordinateScaling_analytic (branches c) z)
  | add a b ha hb => exact ha.add hb
  | scale r a ha => exact (analyticAt_const (v := r)).smul ha
  | logFactor i a ha =>
    let b : Alt X 1 := dlogCoordinate X (Fin.castLE c.branches_le i) (fun _ => 1)
    change AnalyticAt ℂ (fun u => localWedge X (normalizedExpression a u) b) z
    simp only [localWedge_eq]
    exact (ComplexAlternatingWedge.analyticAt _ _ _).comp₂ ha analyticAt_const
  | increase a ha => exact ha

#print axioms normalizedExpression_eq_pullback
#print axioms normalizedExpression_analytic

end CodexAIGC.Sec02ResidueLowerWeight

