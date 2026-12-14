import CodexAIGCKahlerGivenHermitianPointwiseLefschetz

/-! Primitive string bounds and the entire complex exterior direct sum,
for the genuine given-Hermitian source operators. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
namespace GivenHermitianJ
open RealComplexification
variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
attribute [local instance] pairedFrameIndexLinearOrder

theorem sourceComplexPrimitive_high_eq_bot (h : GivenHermitianJ M) (k : ℕ)
    (hk : h.dimension<k) : (h.sourcePrimitive k).baseChange ℂ=⊥ := by
  rw [h.sourcePrimitive_high_eq_bot k hk,Submodule.baseChange_bot]

theorem sourceComplexPrimitive_raising_above_zero (h : GivenHermitianJ M) (k r : ℕ)
    (hk : k≤h.dimension) (hr : h.dimension-k<r) (x : Carrier (⋀[ℝ]^k M))
    (hx : x∈(h.sourcePrimitive k).baseChange ℂ) :
    (h.sourceRaisingPower k r).baseChange ℂ x=0 := by
  obtain ⟨z,rfl⟩ := hx
  have hz : (h.sourceRaisingPower k r).comp (h.sourcePrimitive k).subtype=0 := by
    apply LinearMap.ext
    intro y
    change h.sourceRaisingPower k r (y : ⋀[ℝ]^k M)=0
    exact h.sourcePrimitive_raising_above_zero k r hk hr y y.property
  have he := congrArg (fun f => f.baseChange ℂ) hz
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_zero] at he
  exact congrArg (fun f => f z) he

def sourceComplexWholeLayer (h : GivenHermitianJ M) (k : ℕ)
    (r : primitiveLayerIndex h.dimension k) : Submodule ℂ (⋀[ℂ]^k (Carrier M)) :=
  ((h.sourceRealPrimitiveLayer k r).baseChange ℂ).map
    (exteriorComplexificationBasisEquiv h.pairedFrame k).toLinearMap

theorem sourceComplexWhole_decomposition (h : GivenHermitianJ M) (k : ℕ) :
    DirectSum.IsInternal (h.sourceComplexWholeLayer k) := by
  classical
  have hA : DirectSum.IsInternal (fun r : primitiveLayerIndex h.dimension k =>
      (h.sourceRealPrimitiveLayer k r).baseChange ℂ) :=
    DirectSum.IsInternal.baseChange (ℳ:=h.sourceRealPrimitiveLayer k) (S:=ℂ)
      (h.sourceRealPrimitive_decomposition k)
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · exact LinearMap.iSupIndep_map _ (exteriorComplexificationBasisEquiv h.pairedFrame k).injective
      hA.submodule_iSupIndep
  · change (⨆ r,((h.sourceRealPrimitiveLayer k r).baseChange ℂ).map
      (exteriorComplexificationBasisEquiv h.pairedFrame k).toLinearMap)=⊤
    rw [← Submodule.map_iSup,hA.submodule_iSup_eq_top,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (exteriorComplexificationBasisEquiv h.pairedFrame k).surjective

end GivenHermitianJ
end CodexAIGC.MixedHodge.KahlerCovectorOperators

