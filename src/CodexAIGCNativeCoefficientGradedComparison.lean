import CodexAIGCFilteredQuotientTransport
import CodexAIGCRationalizedMixedHodgeNumbers

/-! The original C tensor_R V weight quotient and its actual induced F
compare canonically with C tensor_K GrW of the rationalized module. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.RationalizedCoefficientMixedHodgeStructure
variable {R : Subring ℝ} {K : Type*} [Field K] [Algebra R K]
  [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] [IsScalarTower R K ℂ]
  {e : K ≃ₐ[R] R ⊗[ℤ] ℚ}
  {V : Type*} [AddCommGroup V] [Module R V] [Module.Finite R V]

def complexWeight (H : RationalizedCoefficientMixedHodgeStructure R K e V) :
    IncreasingFiltration ℂ (ℂ ⊗[R] V) :=
  H.weight.fieldComplexify.comap
    (coefficientFieldComplexEquiv (R:=R) (K:=K) (V:=V)).symm.toLinearMap
    coefficientFieldComplexEquiv.symm.injective

def nativeGradedHodge (H : RationalizedCoefficientMixedHodgeStructure R K e V) (n : ℤ) :
    DecreasingFiltration ℂ (H.complexWeight.Graded n) :=
  QuotientTransport.subquotientFiltration (H.complexWeight.step n) (H.complexWeight.step (n-1)) H.hodge

def nativeNumeratorEquiv (H : RationalizedCoefficientMixedHodgeStructure R K e V) (n : ℤ) :
    H.complexWeight.step n ≃ₗ[ℂ] H.weight.fieldComplexify.step n :=
  (coefficientFieldComplexEquiv (R:=R) (K:=K) (V:=V)).symm.ofSubmodule'
    (H.weight.fieldComplexify.step n)

def nativeWeightGradedEquiv (H : RationalizedCoefficientMixedHodgeStructure R K e V) (n : ℤ) :
    H.complexWeight.Graded n ≃ₗ[ℂ] (ℂ ⊗[K] H.weight.Graded n) :=
  (QuotientTransport.comapGradedEquiv (H.weight.fieldComplexify.step n) (H.weight.fieldComplexify.step (n-1))
    (coefficientFieldComplexEquiv (R:=R) (K:=K) (V:=V)).symm).trans
      (FieldAmbientGraded.ambientGradedComparison (H.weight.step n) (H.weight.step (n-1))
        (H.weight.predecessor_le n))

@[simp] theorem nativeWeightGradedEquiv_class
    (H : RationalizedCoefficientMixedHodgeStructure R K e V) (n : ℤ)
    (x : H.complexWeight.step n) :
    H.nativeWeightGradedEquiv n (gradedClass _ _ x)=
      H.fieldHodge.weightProjection n (H.nativeNumeratorEquiv n x) := by
  change ((QuotientTransport.comapGradedEquiv _ _
    (coefficientFieldComplexEquiv (R:=R) (K:=K) (V:=V)).symm).trans
      (FieldAmbientGraded.ambientGradedComparison _ _ _)) (gradedClass _ _ x) = _
  rw [LinearEquiv.trans_apply,QuotientTransport.comapGradedEquiv_class]
  rfl

theorem nativeWeightGradedEquiv_filtration
    (H : RationalizedCoefficientMixedHodgeStructure R K e V) (n p : ℤ) :
    ((H.nativeGradedHodge n).step p).map (H.nativeWeightGradedEquiv n).toLinearMap =
      (H.fieldHodge.gradedPure n).hodge.step p := by
  apply le_antisymm
  · rintro y ⟨x,⟨z,hz,rfl⟩,rfl⟩
    change H.nativeWeightGradedEquiv n (gradedClass _ _ z) ∈ _
    rw [H.nativeWeightGradedEquiv_class]
    apply H.fieldHodge.weightProjection_mem_hodge n p (H.nativeNumeratorEquiv n z)
    exact hz
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := (H.fieldHodge.mem_graded_hodge_iff n p y).mp hy
    change H.weight.fieldComplexify.step n at x
    let en := H.nativeNumeratorEquiv n
    refine ⟨gradedClass _ _ (en.symm x),⟨en.symm x,?_,rfl⟩,?_⟩
    · change (en (en.symm x)).val ∈ H.fieldHodge.hodge.step p
      rw [en.apply_symm_apply]
      exact hx
    · change H.nativeWeightGradedEquiv n (gradedClass _ _ (en.symm x))=y
      rw [H.nativeWeightGradedEquiv_class]
      change H.fieldHodge.weightProjection n (en (en.symm x))=y
      rw [LinearEquiv.apply_symm_apply]
      exact hxy

end CodexAIGC.MixedHodge.RationalizedCoefficientMixedHodgeStructure
