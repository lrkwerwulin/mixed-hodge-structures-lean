import CodexAIGCGenericGradedCohomologyCounitClasses
import CodexAIGCGenericScalarGradedCohomologyFunctor

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
open scoped TensorProduct
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarWeightedCounit_gradedCohomology_square (D : BoundedWeightedCochain ℂ) (a n : ℤ) :
    (scalarCohomologyGradedNativeEquiv (restrict (algebraMap K ℂ) D) a n).toModuleIso.hom ≫
      (ModuleCat.extendScalars (algebraMap K ℂ)).map
        (restrictedCohomologyWeightGradedHom (algebraMap K ℂ) D a n) ≫
      (ModuleCat.extendRestrictScalarsAdj (algebraMap K ℂ)).counit.app
        (ModuleCat.of ℂ ((D.weighted.cohomologyWeight n).Graded a)) =
    (cohomologyWeightGradedFunctor a n).map (scalarWeightedCounit (K:=K) D) := by
  let C := restrict (algebraMap K ℂ) D
  let e := scalarCohomologyGradedEquiv C a n
  let eN := scalarCohomologyGradedNativeEquiv C a n
  let T := NativeScalarExtension.tensorEquiv (S:=ℂ)
    (ModuleCat.of K ((C.weighted.cohomologyWeight n).Graded a))
  let g := restrictedCohomologyWeightGradedHom (algebraMap K ℂ) D a n
  let ε := (ModuleCat.extendRestrictScalarsAdj (algebraMap K ℂ)).counit.app
    (ModuleCat.of ℂ ((D.weighted.cohomologyWeight n).Graded a))
  apply (cancel_epi e.toModuleIso.inv).mp
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul z x =>
    obtain ⟨v,rfl⟩ := ((C.weighted.cohomologyWeight n).gradedDenominator a).mkQ_surjective x
    let u := scalarCohomologyWeightLift C a n z v
    let w := z ⊗ₜ[K] gradedClass ((C.weighted.cohomologyWeight n).step a)
      ((C.weighted.cohomologyWeight n).step (a-1)) v
    have hu : e.symm w = gradedClass _ _ u :=
      e.symm_apply_eq.mpr (scalarCohomologyGradedEquiv_weightLift C a n z v).symm
    have he : eN (e.symm w) = T.symm w := by
      change T.symm (e (e.symm w)) = T.symm w
      rw [LinearEquiv.apply_symm_apply]
    have hL : ε ((ModuleCat.extendScalars (algebraMap K ℂ)).map g (eN (e.symm w))) =
        z • g (gradedClass _ _ v) :=
      (congrArg (fun y => ε ((ModuleCat.extendScalars (algebraMap K ℂ)).map g y)) he).trans
        (NativeScalarExtension.moduleAdjoint_tensorEquiv_symm_tmul g z (gradedClass _ _ v))
    have hfun := congrArg ModuleCat.Hom.hom
      (cohomologyWeightGradedFunctor_map (scalarWeightedCounit (K:=K) D) a n)
    have hR := (congrArg (fun f : ((scalarComplex C).weighted.cohomologyWeight n).Graded a →ₗ[ℂ]
        (D.weighted.cohomologyWeight n).Graded a => f (e.symm w)) hfun).trans
      ((congrArg ((scalarWeightedCounit (K:=K) D).cohomologyGradedMap a n) hu).trans
        (scalarWeightedCounit_gradedCohomology_weightLift D a n z v))
    exact hL.trans hR.symm

end CodexAIGC.MixedHodge.BoundedWeightedCochain