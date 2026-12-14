import CodexAIGCKahlerGivenHermitianFrameComparison

/-! The actual metric identification between tangent vectors and covectors.
The covector complex structure is the genuine pullback J*, with its necessary
negative sign relative to metric transport of the tangent operator. -/
noncomputable section
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
namespace GivenHermitianJ
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
  [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
theorem metric_injective (h : GivenHermitianJ W) : Function.Injective h.metric := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  by_contra hn
  have hp := h.positive x hn
  have hz : h.metric x x=0 := congrArg (fun f : Module.Dual ℝ W => f x) hx
  linarith

def metricFlatEquiv (h : GivenHermitianJ W) : W ≃ₗ[ℝ] Module.Dual ℝ W :=
  LinearEquiv.ofInjectiveOfFinrankEq h.metric h.metric_injective
    Subspace.dual_finrank_eq.symm

theorem metricFlatEquiv_apply (h : GivenHermitianJ W) (x : W) :
    h.metricFlatEquiv x = h.metric x := rfl

theorem pullback_flat (h : GivenHermitianJ W) (x : W) :
    h.complexStructure.dualMap (h.metricFlatEquiv x) =
      -h.metricFlatEquiv (h.complexStructure x) := by
  ext y
  change h.metric x (h.complexStructure y) = -h.metric (h.complexStructure x) y
  have hs := h.metric_skew x y
  linarith

theorem inverse_flat_pullback (h : GivenHermitianJ W) (f : Module.Dual ℝ W) :
    h.metricFlatEquiv.symm (h.complexStructure.dualMap f) =
      -h.complexStructure (h.metricFlatEquiv.symm f) := by
  apply h.metricFlatEquiv.injective
  rw [LinearEquiv.apply_symm_apply,map_neg,← h.pullback_flat,
    LinearEquiv.apply_symm_apply]

def covectorMetric (h : GivenHermitianJ W) :
    LinearMap.BilinForm ℝ (Module.Dual ℝ W) :=
  h.metric.comp h.metricFlatEquiv.symm.toLinearMap
    h.metricFlatEquiv.symm.toLinearMap

def covectorData (h : GivenHermitianJ W) : GivenHermitianJ (Module.Dual ℝ W) where
  metric := h.covectorMetric
  symmetric f g := h.symmetric _ _
  positive f hf := h.positive (h.metricFlatEquiv.symm f) (by
    intro he
    apply hf
    have hh := congrArg h.metricFlatEquiv he
    simpa only [LinearEquiv.apply_symm_apply,map_zero] using hh)
  complexStructure := h.complexStructure.dualMap
  squared := by
    ext f x
    change f (h.complexStructure (h.complexStructure x)) = -f x
    rw [h.squared_apply,map_neg]
  isometry f g := by
    change h.metric (h.metricFlatEquiv.symm (h.complexStructure.dualMap f))
      (h.metricFlatEquiv.symm (h.complexStructure.dualMap g)) =
      h.metric (h.metricFlatEquiv.symm f) (h.metricFlatEquiv.symm g)
    rw [h.inverse_flat_pullback,h.inverse_flat_pullback,map_neg,map_neg,LinearMap.neg_apply,neg_neg]
    exact h.isometry _ _

def covector_sourceOmega (h : GivenHermitianJ W) : ⋀[ℝ]^2 (Module.Dual ℝ W) :=
  -h.covectorData.omega

theorem covector_sourceOmega_flat_pairing (h : GivenHermitianJ W) (v w : W) :
    h.covectorData.exteriorMetric 2 h.covector_sourceOmega
      (exteriorPower.ιMulti ℝ 2 ![h.metricFlatEquiv v,h.metricFlatEquiv w]) =
      h.metric (h.complexStructure v) w := by
  simp only [covector_sourceOmega,map_neg,LinearMap.neg_apply]
  rw [h.covectorData.omega_characterization]
  change -h.metric (h.metricFlatEquiv.symm
    (h.complexStructure.dualMap (h.metricFlatEquiv v)))
      (h.metricFlatEquiv.symm (h.metricFlatEquiv w)) = _
  rw [h.inverse_flat_pullback,LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply,map_neg,LinearMap.neg_apply,neg_neg]
end GivenHermitianJ
end CodexAIGC.MixedHodge.KahlerCovectorOperators