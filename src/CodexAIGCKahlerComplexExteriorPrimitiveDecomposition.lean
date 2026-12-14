import CodexAIGCKahlerCorrectedComplexPrimitiveDecomposition
import CodexAIGCKahlerExteriorTypes

/-! The corrected primitive direct sum inside the actual complex exterior
power, transported through the already proved universal scalar-extension
comparison (including arbitrary alternating generators and multiplication). -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

def correctedComplexExteriorPrimitiveLayer (b : PairedFrame n M) (k : ℕ) (p : ℤ)
    (r : primitiveLayerIndex n k) : Submodule ℂ (⋀[ℂ]^k (Carrier M)) :=
  (correctedComplexPrimitiveLayer b k p r).map (exteriorComplexificationBasisEquiv b k).toLinearMap

theorem correctedComplexExteriorPrimitive_layers_span (b : PairedFrame n M) (k : ℕ) (p : ℤ) :
    (⨆ r : primitiveLayerIndex n k,correctedComplexExteriorPrimitiveLayer b k p r) =
      complexExteriorType b k p := by
  change (⨆ r,(correctedComplexPrimitiveLayer b k p r).map (exteriorComplexificationBasisEquiv b k).toLinearMap) =
    (exteriorHodgeComponents b k p).map (exteriorComplexificationBasisEquiv b k).toLinearMap
  rw [← Submodule.map_iSup,correctedComplexPrimitive_layers_span]

theorem correctedComplexExteriorPrimitive_decomposition (b : PairedFrame n M) (k : ℕ) (p : ℤ) :
    DirectSum.IsInternal (fun r : primitiveLayerIndex n k =>
      (correctedComplexExteriorPrimitiveLayer b k p r).comap (complexExteriorType b k p).subtype) := by
  classical
  apply relativeSubmodules_internal
  · apply LinearMap.iSupIndep_map (exteriorComplexificationBasisEquiv b k).toLinearMap
      (exteriorComplexificationBasisEquiv b k).injective
    exact (complexPrimitiveLayers_internal b k).submodule_iSupIndep.mono
      (fun r => by rw [correctedComplexPrimitiveLayer_eq_spectral]; exact inf_le_left)
  · intro r
    change (correctedComplexPrimitiveLayer b k p r).map (exteriorComplexificationBasisEquiv b k).toLinearMap ≤
      (exteriorHodgeComponents b k p).map (exteriorComplexificationBasisEquiv b k).toLinearMap
    apply Submodule.map_mono
    rw [correctedComplexPrimitiveLayer_eq_spectral]
    exact inf_le_right
  · exact correctedComplexExteriorPrimitive_layers_span b k p

end CodexAIGC.MixedHodge.KahlerCovectorOperators