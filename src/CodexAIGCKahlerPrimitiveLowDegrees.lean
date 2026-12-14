import CodexAIGCKahlerPrimitiveHodgeProjections

/-! Negative primitive degrees are zero; real degrees zero and one are
entirely primitive. These low-degree facts are derived from the actual
primitive decomposition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

theorem framePrimitiveDegree_negative (b : PairedFrame n M) (s : ℤ) (hs : s<0) :
    framePrimitiveDegree b s=⊥ := by
  rw [framePrimitiveDegree,signedExteriorDegree,if_neg (not_le.mpr hs),inf_bot_eq]

theorem framePrimitiveRaisingLayer_negative (b : PairedFrame n M) (k r : ℕ)
    (h : (k:ℤ)-2*(r:ℤ)<0) : framePrimitiveRaisingLayer b k r=⊥ := by
  rw [framePrimitiveRaisingLayer,framePrimitiveDegree_negative b _ h,Submodule.map_bot]

theorem primitiveDegreeInDegree_low_eq_top (b : PairedFrame n M) (j : ℕ) (hj : j<2) :
    primitiveDegreeInDegree b j=⊤ := by
  have hs : (⨆ r,framePrimitiveRaisingLayer b j r)=framePrimitiveRaisingLayer b j 0 := by
    apply le_antisymm
    · refine iSup_le fun r => ?_
      by_cases hr : r=0
      · subst r; exact le_rfl
      · rw [framePrimitiveRaisingLayer_negative b j r (by omega)]
        exact bot_le
    · exact le_iSup _ 0
  have hp : framePrimitiveDegree b (j:ℤ)=(⋀[ℝ]^j M) := by
    simpa only [framePrimitiveRaisingLayer,Nat.cast_zero,mul_zero,sub_zero,pow_zero,
      Module.End.one_eq_id,Submodule.map_id] using hs.symm.trans (frame_primitive_layers_span b j)
  rw [primitiveDegreeInDegree,hp]
  ext x
  simp

variable [FiniteDimensional ℝ M]

theorem primitiveDegree_hodgeProjection_mem_all (b : PairedFrame n M) (j : ℕ) (p : ℤ)
    {x : Carrier (⋀[ℝ]^j M)} (hx : x ∈ (primitiveDegreeInDegree b j).baseChange ℂ) :
    SplitProjection.projection (exteriorHodgeComponents b j)
      (exteriorHodgeComponents_internal b j) p x ∈ (primitiveDegreeInDegree b j).baseChange ℂ := by
  by_cases hj : j<2
  · rw [primitiveDegreeInDegree_low_eq_top b j hj,Submodule.baseChange_top]
    trivial
  · obtain ⟨t,ht⟩ : ∃ t,j=t+2 := ⟨j-2,by omega⟩
    subst j
    exact primitiveDegree_hodgeProjection_mem b t p hx

end CodexAIGC.MixedHodge.KahlerCovectorOperators