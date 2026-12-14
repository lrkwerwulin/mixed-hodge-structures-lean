import CodexAIGCGenericScalarCohomologyClasses

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
open scoped TensorProduct
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

def scalarCohomologyWeightLift (C : BoundedWeightedCochain K) (a n : ℤ)
    (z : ℂ) (x : (C.weighted.cohomologyWeight n).step a) :
    ((scalarComplex C).weighted.cohomologyWeight n).step a :=
  ⟨(scalarCohomologyTensorEquiv C n).symm (z ⊗ₜ[K] x.val),by
    rw [scalarCohomology_weight_comap C a n]
    change scalarCohomologyTensorEquiv C n
      ((scalarCohomologyTensorEquiv C n).symm (z ⊗ₜ[K] x.val)) ∈
        ((C.weighted.cohomologyWeight n).step a).baseChange ℂ
    rw [LinearEquiv.apply_symm_apply]
    exact Submodule.tmul_mem_baseChange_of_mem z x.property⟩

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarCohomologyNumeratorEquiv_weightLift (C : BoundedWeightedCochain K) (a n : ℤ)
    (z : ℂ) (x : (C.weighted.cohomologyWeight n).step a) :
    scalarCohomologyNumeratorEquiv C a n (scalarCohomologyWeightLift C a n z x) = z ⊗ₜ[K] x := by
  have hinj : Function.Injective (((C.weighted.cohomologyWeight n).step a).subtype.baseChange ℂ) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  apply hinj
  have h := scalarCohomologyNumeratorEquiv_embedding C a n (scalarCohomologyWeightLift C a n z x)
  exact h.trans ((scalarCohomologyTensorEquiv C n).apply_symm_apply (z ⊗ₜ[K] x.val))

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarCohomologyGradedEquiv_weightLift (C : BoundedWeightedCochain K) (a n : ℤ)
    (z : ℂ) (x : (C.weighted.cohomologyWeight n).step a) :
    scalarCohomologyGradedEquiv C a n
      (gradedClass _ _ (scalarCohomologyWeightLift C a n z x)) =
      z ⊗ₜ[K] gradedClass ((C.weighted.cohomologyWeight n).step a)
        ((C.weighted.cohomologyWeight n).step (a-1)) x := by
  exact (scalarCohomologyGradedEquiv_class C a n (scalarCohomologyWeightLift C a n z x)).trans
    ((congrArg (FieldAmbientGraded.complexGradedProjection
      ((C.weighted.cohomologyWeight n).step a) ((C.weighted.cohomologyWeight n).step (a-1)))
      (scalarCohomologyNumeratorEquiv_weightLift C a n z x)).trans
      (FieldAmbientGraded.complexGradedProjection_tmul _ _ z x))

end CodexAIGC.MixedHodge.BoundedWeightedCochain