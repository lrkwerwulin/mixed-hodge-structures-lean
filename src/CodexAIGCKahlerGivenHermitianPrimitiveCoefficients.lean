import CodexAIGCKahlerGivenHermitianSourceComplete

/-! Uniqueness of actual lower primitive coefficients, beyond uniqueness
of their images in the internal direct sum. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
namespace GivenHermitianJ
open RealComplexification
variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
attribute [local instance] pairedFrameIndexLinearOrder

def sourcePrimitiveCoefficientMap (h : GivenHermitianJ M) (k : ℕ)
    (r : primitiveLayerIndex h.dimension k) (hr : 2*r.val≤k) :
    Carrier (⋀[ℝ]^(k-2*r.val) M) →ₗ[ℂ] Carrier (⋀[ℝ]^k M) :=
  ((exteriorDegreeCast (raisingDegree (k-2*r.val) r.val) k
    (by rw [raisingDegree_eq]; omega)).toLinearMap.comp
      (h.sourceRaisingPower (k-2*r.val) r.val)).baseChange ℂ

theorem sourcePrimitiveCoefficientMap_injective (h : GivenHermitianJ M) (k : ℕ)
    (r : primitiveLayerIndex h.dimension k) (hr : 2*r.val≤k) :
    Function.Injective (h.sourcePrimitiveCoefficientMap k r hr) := by
  have hbR : (k:ℝ) ≤ (h.dimension:ℝ)+(r.val:ℝ) := by
    have hb : (k:ℝ)-(h.dimension:ℝ)≤(r.val:ℝ) := r.property
    linarith
  have hb : k≤h.dimension+r.val := by exact_mod_cast hbR
  have hk' : k-2*r.val≤h.dimension := by omega
  have hr' : r.val≤h.dimension-(k-2*r.val) := by omega
  apply Coefficient.baseChange_injective
  exact (exteriorDegreeCast (raisingDegree (k-2*r.val) r.val) k
    (by rw [raisingDegree_eq]; omega)).injective.comp
      (h.sourceRaisingPower_injective (k-2*r.val) r.val hk' hr')

theorem sourcePrimitiveLayer_preimage_unique (h : GivenHermitianJ M) (k : ℕ)
    (r : primitiveLayerIndex h.dimension k) (hr : 2*r.val≤k)
    (x y : Carrier (⋀[ℝ]^(k-2*r.val) M))
    (he : h.sourcePrimitiveCoefficientMap k r hr x=h.sourcePrimitiveCoefficientMap k r hr y) :
    x=y := h.sourcePrimitiveCoefficientMap_injective k r hr he

theorem sourcePrimitiveLayer_existsUnique (h : GivenHermitianJ M) (k : ℕ) (p : ℤ)
    (r : primitiveLayerIndex h.dimension k) (hr : 2*r.val≤k)
    (y : Carrier (⋀[ℝ]^k M)) (hy : y∈h.sourcePrimitiveBidegreeLayer k p r) :
    ∃! x : Carrier (⋀[ℝ]^(k-2*r.val) M),
      x∈((h.sourcePrimitive (k-2*r.val)).baseChange ℂ) ⊓
        (h.covectorHodgeStructure.toFieldPure.exteriorPower (k-2*r.val)).component
          (p-(r.val:ℤ)) (((k-2*r.val:ℕ):ℤ)-(p-(r.val:ℤ))) ∧
      h.sourcePrimitiveCoefficientMap k r hr x=y := by
  rw [sourcePrimitiveBidegreeLayer,dif_pos hr] at hy
  obtain ⟨x,hx,he⟩ := hy
  refine ⟨x,⟨hx,he⟩,?_⟩
  intro z hz
  exact h.sourcePrimitiveCoefficientMap_injective k r hr (hz.2.trans he.symm)

end GivenHermitianJ
end CodexAIGC.MixedHodge.KahlerCovectorOperators


