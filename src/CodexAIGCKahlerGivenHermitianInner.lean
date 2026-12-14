import CodexAIGCKahlerGivenHermitianData

/-! The auxiliary Hermitian inner product on the original real carrier.
Its real part is the given metric; it is used only to select a paired frame.
 -/
noncomputable section
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators.GivenHermitianJ
variable {M : Type*} [AddCommGroup M] [Module ℝ M]

@[reducible] def complexInnerCore (h : GivenHermitianJ M) :
    letI := h.complexModule
    InnerProductSpace.Core ℂ M := by
  letI := h.complexModule
  refine { inner := fun x y => ⟨h.metric x y,h.metric (h.complexStructure x) y⟩
           conj_inner_symm := ?_
           re_inner_nonneg := ?_
           add_left := ?_
           smul_left := ?_
           definite := ?_ }
  · intro x y
    apply Complex.ext
    · exact h.symmetric y x
    · change -h.metric (h.complexStructure y) x = h.metric (h.complexStructure x) y
      rw [h.metric_skew y x,h.symmetric y (h.complexStructure x)]
      simp
  · intro x
    change 0≤h.metric x x
    by_cases hx : x=0
    · simp [hx]
    · exact le_of_lt (h.positive x hx)
  · intro x y z
    apply Complex.ext <;> simp only [map_add,LinearMap.add_apply,Complex.add_re,Complex.add_im]
  · intro x y z
    rw [h.complex_smul_formula]
    apply Complex.ext <;>
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
        h.squared_apply,map_neg,LinearMap.neg_apply,h.metric_skew,Complex.mul_re,Complex.mul_im,
        Complex.conj_re,Complex.conj_im] <;> ring
  · intro x hx
    have hr := congrArg Complex.re hx
    change h.metric x x=0 at hr
    by_contra hn
    exact (ne_of_gt (h.positive x hn)) hr
end CodexAIGC.MixedHodge.KahlerCovectorOperators.GivenHermitianJ