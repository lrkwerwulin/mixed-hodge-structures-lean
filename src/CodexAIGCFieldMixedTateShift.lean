import CodexAIGCFieldMixedHodgeStructure
import CodexAIGCTateRealPurityTransport

/-! Genuine coefficient-field Tate reindexing, derived on actual weight
quotients and real scalar extensions. No twisted purity is an input. This
is the basis-normalized mixed structure, not a literal lattice carrier. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  {V : Type*} [AddCommGroup V] [Module K V]

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
private theorem fieldQuotientEq_hodge (P Q Q' : Submodule K V) (h : Q=Q')
    (F : Submodule ℂ (ℂ ⊗[K] V)) :
    (F.comap (P.subtype.baseChange ℂ)).map ((relativeSubspace P Q).mkQ.baseChange ℂ) =
      ((F.comap (P.subtype.baseChange ℂ)).map ((relativeSubspace P Q').mkQ.baseChange ℂ)).comap
        ((Submodule.quotEquivOfEq (relativeSubspace P Q) (relativeSubspace P Q')
          (congrArg (relativeSubspace P) h)).toLinearMap.baseChange ℂ) := by
  subst Q'
  have he : (Submodule.quotEquivOfEq (relativeSubspace P Q) (relativeSubspace P Q)
      (congrArg (relativeSubspace P) rfl)).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (relativeSubspace P Q).mkQ_surjective x
    exact Submodule.quotEquivOfEq_mk _ _ _ v
  rw [he,LinearMap.baseChange_id,Submodule.comap_id]

def fieldTateGradedEquiv (W : IncreasingFiltration K V) (r n : ℤ) :
    (W.shift (2*r)).Graded n ≃ₗ[K] W.Graded (n+2*r) :=
  Submodule.quotEquivOfEq _ _
    (congrArg (relativeSubspace (W.step (n+2*r)))
      (congrArg W.step (show n-1+2*r=n+2*r-1 by omega)))

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem fieldTateGraded_hodge (W : IncreasingFiltration K V)
    (F : DecreasingFiltration ℂ (ℂ ⊗[K] V)) (r n p : ℤ) :
    (inducedFieldGradedHodge (W.shift (2*r)) (F.shift r) n).step p =
      ((inducedFieldGradedHodge W F (n+2*r)).step (p+r)).comap
        ((fieldTateGradedEquiv W r n).toLinearMap.baseChange ℂ) := by
  exact fieldQuotientEq_hodge (W.step (n+2*r)) (W.step (n-1+2*r)) (W.step (n+2*r-1))
    (congrArg W.step (show n-1+2*r=n+2*r-1 by omega)) (F.step (p+r))

theorem fieldTateGraded_realHodge (W : IncreasingFiltration K V)
    (F : DecreasingFiltration ℂ (ℂ ⊗[K] V)) (r n p : ℤ) :
    (inducedRealFieldGradedHodge (W.shift (2*r)) (F.shift r) n).step p =
      ((inducedRealFieldGradedHodge W F (n+2*r)).step (p+r)).comap
        ((((fieldTateGradedEquiv W r n).toLinearMap.baseChange ℝ).baseChange ℂ)) := by
  apply Submodule.ext
  intro x
  change CoefficientRealification.complexEquiv x ∈
    (inducedFieldGradedHodge (W.shift (2*r)) (F.shift r) n).step p ↔ _
  rw [fieldTateGraded_hodge]
  change (fieldTateGradedEquiv W r n).toLinearMap.baseChange ℂ
      (CoefficientRealification.complexEquiv x) ∈ (inducedFieldGradedHodge W F (n+2*r)).step (p+r) ↔
    CoefficientRealification.complexEquiv
      ((((fieldTateGradedEquiv W r n).toLinearMap.baseChange ℝ).baseChange ℂ) x) ∈
      (inducedFieldGradedHodge W F (n+2*r)).step (p+r)
  rw [CoefficientTatePurity.realBasis_complex_naturality]

namespace FieldMixedHodgeStructure
variable [FiniteDimensional K V]

def tateShift (H : FieldMixedHodgeStructure K V) (r : ℤ) : FieldMixedHodgeStructure K V where
  weight := H.weight.shift (2*r)
  hodge := H.hodge.shift r
  graded_pure n := by
    have hp := isRealPure_shift (inducedRealFieldGradedHodge H.weight H.hodge (n+2*r))
      (n+2*r) r (H.graded_pure (n+2*r))
    have ht := CoefficientTatePurity.isRealPure_comap_coefficientEquiv
      (fieldTateGradedEquiv H.weight r n)
      ((inducedRealFieldGradedHodge H.weight H.hodge (n+2*r)).shift r) ((n+2*r)-2*r) hp
    rw [show (n+2*r)-2*r=n by omega] at ht
    intro p
    rw [fieldTateGraded_realHodge,fieldTateGraded_realHodge]
    exact ht p

end FieldMixedHodgeStructure
end CodexAIGC.MixedHodge
