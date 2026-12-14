import CodexAIGCKahlerGivenHermitianComplexLefschetz
import CodexAIGCKahlerGivenHermitianRealDecomposition

/-! Source-facing pointwise complex covector conclusions for arbitrary actual
finite Hermitian data. The displayed source typos are corrected to k-2r,
(p-r,q-r), and target (n-q,n-p). No harmonic/cohomology conclusion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
namespace GivenHermitianJ
open RealComplexification
variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
attribute [local instance] pairedFrameIndexLinearOrder

def sourceComplexExteriorPrimitiveLayer (h : GivenHermitianJ M) (k : ℕ) (p : ℤ)
    (r : primitiveLayerIndex h.dimension k) : Submodule ℂ (⋀[ℂ]^k (Carrier M)) :=
  (h.sourcePrimitiveBidegreeLayer k p r).map
    (exteriorComplexificationBasisEquiv h.pairedFrame k).toLinearMap

theorem sourceComplexExteriorPrimitive_decomposition (h : GivenHermitianJ M)
    (k : ℕ) (p q : ℤ) (hpq : p+q=(k:ℤ)) :
    DirectSum.IsInternal (fun r : primitiveLayerIndex h.dimension k =>
      (h.sourceComplexExteriorPrimitiveLayer k p r).comap (h.exteriorType k p q).subtype) := by
  rw [h.exteriorType_on_weight k p q hpq]
  simp only [sourceComplexExteriorPrimitiveLayer,h.sourcePrimitiveBidegreeLayer_eq]
  exact correctedComplexExteriorPrimitive_decomposition h.pairedFrame k p

def sourceComplexExteriorRaisingPower (h : GivenHermitianJ M) (k r : ℕ) :
    (⋀[ℂ]^k (Carrier M)) →ₗ[ℂ] (⋀[ℂ]^(raisingDegree k r) (Carrier M)) :=
  (exteriorComplexificationBasisEquiv h.pairedFrame (raisingDegree k r)).toLinearMap.comp
    (((h.sourceRaisingPower k r).baseChange ℂ).comp
      (exteriorComplexificationBasisEquiv h.pairedFrame k).symm.toLinearMap)

theorem sourceComplexExteriorRaisingPower_injective (h : GivenHermitianJ M)
    (k r : ℕ) (hk : k≤h.dimension) (hr : r≤h.dimension-k) :
    Function.Injective (h.sourceComplexExteriorRaisingPower k r) :=
  (exteriorComplexificationBasisEquiv h.pairedFrame (raisingDegree k r)).injective.comp
    ((h.sourceComplexRaisingPower_injective k r hk hr).comp
      (exteriorComplexificationBasisEquiv h.pairedFrame k).symm.injective)

theorem sourceComplexExterior_primitive_iff_power_zero (h : GivenHermitianJ M)
    (k : ℕ) (hk : k≤h.dimension) (x : ⋀[ℂ]^k (Carrier M)) :
    (h.sourceLoweringOnDegree k).baseChange ℂ
      ((exteriorComplexificationBasisEquiv h.pairedFrame k).symm x)=0 ↔
      h.sourceComplexExteriorRaisingPower k (h.dimension-k+1) x=0 := by
  rw [h.sourceComplexPrimitive_iff_power_zero k hk]
  exact ((exteriorComplexificationBasisEquiv h.pairedFrame
    (raisingDegree k (h.dimension-k+1))).map_eq_zero_iff).symm

def sourceComplexExteriorBidegreeEquiv (h : GivenHermitianJ M) (k : ℕ)
    (hk : k≤h.dimension) (p q : ℤ) (hpq : p+q=(k:ℤ)) :
    h.exteriorType k p q ≃ₗ[ℂ]
      h.exteriorType (2*h.dimension-k) ((h.dimension:ℤ)-q) ((h.dimension:ℤ)-p) :=
  ((Submodule.equivMapOfInjective
    (exteriorComplexificationBasisEquiv h.pairedFrame k).toLinearMap
    (exteriorComplexificationBasisEquiv h.pairedFrame k).injective
    ((h.covectorHodgeStructure.toFieldPure.exteriorPower k).component p q)).symm.trans
      (h.sourceHardLefschetzBidegreeEquiv k hk p q hpq)).trans
        (Submodule.equivMapOfInjective
          (exteriorComplexificationBasisEquiv h.pairedFrame (2*h.dimension-k)).toLinearMap
          (exteriorComplexificationBasisEquiv h.pairedFrame (2*h.dimension-k)).injective
          ((h.covectorHodgeStructure.toFieldPure.exteriorPower (2*h.dimension-k)).component
            ((h.dimension:ℤ)-q) ((h.dimension:ℤ)-p)))

end GivenHermitianJ
end CodexAIGC.MixedHodge.KahlerCovectorOperators
