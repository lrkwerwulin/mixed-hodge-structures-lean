import CodexAIGCKahlerGivenHermitianSourceComplete
import CodexAIGCKahlerLoweringComplexification

/-! Prepared primitive comparison between actual complex contractions and
actual scalar extension of the intrinsic source metric adjoint. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
namespace GivenHermitianJ
open RealComplexification
variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
attribute [local instance] pairedFrameIndexLinearOrder

theorem sourcePrimitive_preimage_of_complexLambda_zero (h : GivenHermitianJ M)
    (k : ℕ) (x : ⋀[ℂ]^k (Carrier M))
    (hx : complexFrameLowering h.pairedFrame x=0) :
    (h.sourceLoweringOnDegree k).baseChange ℂ
      ((exteriorComplexificationBasisEquiv h.pairedFrame k).symm x)=0 := by
  by_cases hk : k<2
  · rw [h.sourceLoweringOnDegree_low_eq_zero k hk,LinearMap.baseChange_zero]
    rfl
  · obtain ⟨t,rfl⟩ : ∃t,k=t+2 := ⟨k-2,by omega⟩
    have hx' : complexKahlerLowering h.pairedFrame t x=0 := by
      apply Subtype.ext
      rw [complexKahlerLowering_coe]
      exact hx
    have hs := LinearMap.congr_fun (degreeLefschetzLowering_complexification h.pairedFrame t)
      ((exteriorComplexificationBasisEquiv h.pairedFrame (t+2)).symm x)
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply] at hs
    have hy : (degreeLefschetzLowering h.pairedFrame t).baseChange ℂ
        ((exteriorComplexificationBasisEquiv h.pairedFrame (t+2)).symm x)=0 := by
      apply (exteriorComplexificationBasisEquiv h.pairedFrame t).injective
      rw [hs,hx',map_zero]
    have hm : h.sourceLoweringOnDegree (t+2)=
        (⋀[ℝ]^t M).subtype.comp (h.sourceDegreeLowering t) := by
      apply LinearMap.ext
      intro z
      exact h.sourceLoweringOnDegree_adjoints t z
    rw [hm,LinearMap.baseChange_comp,LinearMap.comp_apply,sourceDegreeLowering,
      h.degreeLowering_eq_frame,LinearMap.baseChange_neg,LinearMap.neg_apply,hy,neg_zero,map_zero]

end GivenHermitianJ
end CodexAIGC.MixedHodge.KahlerCovectorOperators
