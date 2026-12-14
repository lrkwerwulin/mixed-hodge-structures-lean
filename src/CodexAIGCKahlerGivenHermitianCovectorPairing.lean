import CodexAIGCKahlerGivenHermitianCovectorTransport

/-! The canonical exterior dual pairing identifies the covector Kähler
bivector with the original tangent-space two-form g(Jv,w). -/
noncomputable section
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
namespace GivenHermitianJ
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
  [FiniteDimensional ℝ W]

theorem covectorMetric_flat_right (h : GivenHermitianJ W)
    (f : Module.Dual ℝ W) (x : W) :
    h.covectorMetric f (h.metricFlatEquiv x) = f x := by
  change h.metric (h.metricFlatEquiv.symm f)
    (h.metricFlatEquiv.symm (h.metricFlatEquiv x)) = f x
  rw [LinearEquiv.symm_apply_apply]
  have he : h.metric (h.metricFlatEquiv.symm f) = f :=
    h.metricFlatEquiv.apply_symm_apply f
  exact congrArg (fun q : Module.Dual ℝ W => q x) he

theorem covector_exteriorMetric_pairing (h : GivenHermitianJ W) (k : ℕ)
    (z : ⋀[ℝ]^k (Module.Dual ℝ W)) (u : ⋀[ℝ]^k W) :
    h.covectorData.exteriorMetric k z (exteriorPower.map k h.metricFlatEquiv.toLinearMap u) =
      exteriorPower.pairingDual ℝ W k z u := by
  have he : (h.covectorData.exteriorMetric k).compl₂
      (exteriorPower.map k h.metricFlatEquiv.toLinearMap) =
      exteriorPower.pairingDual ℝ W k := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    change h.covectorData.exteriorMetric k (exteriorPower.ιMulti ℝ k v)
      (exteriorPower.map k h.metricFlatEquiv.toLinearMap (exteriorPower.ιMulti ℝ k w)) =
      exteriorPower.pairingDual ℝ W k (exteriorPower.ιMulti ℝ k v) (exteriorPower.ιMulti ℝ k w)
    rw [exteriorPower.map_apply_ιMulti,h.covectorData.exteriorMetric_determinant,
      exteriorPower.pairingDual_ιMulti_ιMulti]
    congr 1
    ext i j
    exact h.covectorMetric_flat_right (v j) (w i)
  exact congrArg (fun q : (⋀[ℝ]^k (Module.Dual ℝ W)) →ₗ[ℝ]
    Module.Dual ℝ (⋀[ℝ]^k W) => q z u) he

theorem covector_sourceOmega_pairing (h : GivenHermitianJ W) (v w : W) :
    exteriorPower.pairingDual ℝ W 2 h.covector_sourceOmega
      (exteriorPower.ιMulti ℝ 2 ![v,w]) = h.metric (h.complexStructure v) w := by
  rw [← h.covector_exteriorMetric_pairing,
    exteriorPower.map_apply_ιMulti]
  exact h.covector_sourceOmega_flat_pairing v w
end GivenHermitianJ
end CodexAIGC.MixedHodge.KahlerCovectorOperators