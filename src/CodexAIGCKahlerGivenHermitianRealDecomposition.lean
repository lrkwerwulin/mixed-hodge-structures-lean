import CodexAIGCKahlerGivenHermitianDecomposition

/-! Full real source-sign primitive direct sum and primitive string bounds. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
namespace GivenHermitianJ
open RealComplexification
variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
attribute [local instance] pairedFrameIndexLinearOrder

theorem sourcePrimitive_raising_above_zero (h : GivenHermitianJ M) (k r : ℕ)
    (hk : k≤h.dimension) (hr : h.dimension-k<r) (x : ⋀[ℝ]^k M)
    (hx : x∈h.sourcePrimitive k) : h.sourceRaisingPower k r x = 0 := by
  rw [sourceRaisingPower,LinearMap.smul_apply]
  apply smul_eq_zero_of_right
  apply Subtype.ext
  rw [degreeLefschetzRaisingPower_coe]
  rw [h.sourcePrimitive_eq_frame,primitiveDegreeInDegree_eq_kernel] at hx
  exact frame_primitive_raising_above_zero h.pairedFrame k r x hk hx hr

def sourceRealPrimitiveLayer (h : GivenHermitianJ M) (k : ℕ)
    (r : primitiveLayerIndex h.dimension k) : Submodule ℝ (⋀[ℝ]^k M) :=
  if hr : 2*r.val≤k then
    (h.sourcePrimitive (k-2*r.val)).map
      ((exteriorDegreeCast (raisingDegree (k-2*r.val) r.val) k
        (by rw [raisingDegree_eq]; omega)).toLinearMap.comp
          (h.sourceRaisingPower (k-2*r.val) r.val))
  else ⊥

theorem sourceRealPrimitiveLayer_eq (h : GivenHermitianJ M) (k : ℕ)
    (r : primitiveLayerIndex h.dimension k) :
    h.sourceRealPrimitiveLayer k r = primitiveLayerInDegree h.pairedFrame k r := by
  by_cases hr : 2*r.val≤k
  · rw [sourceRealPrimitiveLayer,dif_pos hr,h.sourcePrimitive_eq_frame,
      primitiveLayerInDegree_eq_image h.pairedFrame k r (k-2*r.val) (by omega)]
    rw [sourceRaisingPower,LinearMap.comp_smul]
    exact map_smul_nonzero_eq _ _ _ (pow_ne_zero _ (by norm_num))
  · rw [sourceRealPrimitiveLayer,dif_neg hr]
    have hz := framePrimitiveRaisingLayer_negative h.pairedFrame k r.val (by omega : (k:ℤ)-2*(r.val:ℤ)<0)
    simp only [primitiveLayerInDegree,hz,Submodule.comap_bot,Submodule.ker_subtype]

theorem sourceRealPrimitive_decomposition (h : GivenHermitianJ M) (k : ℕ) :
    DirectSum.IsInternal (h.sourceRealPrimitiveLayer k) := by
  have he : h.sourceRealPrimitiveLayer k=primitiveLayerInDegree h.pairedFrame k := by
    funext r
    exact h.sourceRealPrimitiveLayer_eq k r
  rw [he]
  exact frame_primitive_decomposition h.pairedFrame k

end GivenHermitianJ
end CodexAIGC.MixedHodge.KahlerCovectorOperators

