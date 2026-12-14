import CodexAIGCKahlerGivenHermitianPrimitive

/-! Actual primitive layers for the source sign, including the corrected
lower degree k-2r and lower bidegree (p-r,q-r). -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification

theorem map_smul_nonzero_eq {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (P : Submodule K A) (f : A →ₗ[K] B)
    (c : K) (hc : c≠0) : P.map (c • f)=P.map f := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨c • x,P.smul_mem c hx,by simp⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨c⁻¹ • x,P.smul_mem _ hx,by simp [hc]⟩

namespace GivenHermitianJ
variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
attribute [local instance] pairedFrameIndexLinearOrder

theorem sourceRaisingPower_baseChange (h : GivenHermitianJ M) (k r : ℕ) :
    (h.sourceRaisingPower k r).baseChange ℂ =
      ((-1:ℂ)^r) • (degreeLefschetzRaisingPower h.pairedFrame k r).baseChange ℂ := by
  rw [sourceRaisingPower,LinearMap.baseChange_smul,← algebraMap_smul ℂ ((-1:ℝ)^r)]
  simp

def sourcePrimitiveBidegreeLayer (h : GivenHermitianJ M) (k : ℕ) (p : ℤ)
    (r : primitiveLayerIndex h.dimension k) : Submodule ℂ (Carrier (⋀[ℝ]^k M)) :=
  if hr : 2*r.val≤k then
    (((h.sourcePrimitive (k-2*r.val)).baseChange ℂ) ⊓
      (h.covectorHodgeStructure.toFieldPure.exteriorPower (k-2*r.val)).component
        (p-(r.val:ℤ)) (((k-2*r.val:ℕ):ℤ)-(p-(r.val:ℤ)))).map
      (((exteriorDegreeCast (raisingDegree (k-2*r.val) r.val) k
        (by rw [raisingDegree_eq]; omega)).toLinearMap.comp
          (h.sourceRaisingPower (k-2*r.val) r.val)).baseChange ℂ)
  else ⊥

theorem sourcePrimitiveBidegreeLayer_eq (h : GivenHermitianJ M) (k : ℕ) (p : ℤ)
    (r : primitiveLayerIndex h.dimension k) :
    h.sourcePrimitiveBidegreeLayer k p r =
      correctedComplexPrimitiveLayer h.pairedFrame k p r := by
  by_cases hr : 2*r.val≤k
  · rw [sourcePrimitiveBidegreeLayer,dif_pos hr,correctedComplexPrimitiveLayer,dif_pos hr,
      h.sourcePrimitive_eq_frame]
    rw [sourceRaisingPower,LinearMap.comp_smul,LinearMap.baseChange_smul,
      ← algebraMap_smul ℂ ((-1:ℝ)^r.val)]
    simpa only [degreePrimitiveRaising,covectorHodgeStructure,exteriorHodgeComponents]
      using map_smul_nonzero_eq _ _ (algebraMap ℝ ℂ ((-1:ℝ)^r.val))
        (by simp)
  · simp only [sourcePrimitiveBidegreeLayer,correctedComplexPrimitiveLayer,dif_neg hr]

theorem sourcePrimitiveBidegree_decomposition (h : GivenHermitianJ M) (k : ℕ) (p : ℤ) :
    DirectSum.IsInternal (fun r : primitiveLayerIndex h.dimension k =>
      (h.sourcePrimitiveBidegreeLayer k p r).comap
        ((h.covectorHodgeStructure.toFieldPure.exteriorPower k).component p ((k:ℤ)-p)).subtype) := by
  simp_rw [h.sourcePrimitiveBidegreeLayer_eq]
  exact correctedComplexPrimitive_decomposition h.pairedFrame k p

end GivenHermitianJ
end CodexAIGC.MixedHodge.KahlerCovectorOperators

