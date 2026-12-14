import CodexAIGCGenericScalarCohomologyGenerators
import CodexAIGCNativeScalarAdjointTensor
import CodexAIGCCoefficientCohomologyCounitCoherence
import CodexAIGCGenericWeightedScalarCounit
import CodexAIGCGenericHomologyComparison

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
open scoped TensorProduct
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
local instance scalarCounitCohomologyPreserves :
    (ModuleCat.extendScalars (algebraMap K ℂ)).PreservesHomology :=
  Comparison.extendScalars_preservesHomology (algebraMap K ℂ)
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat K ℂ))

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarWeightedCounit_cohomology_weightLift (D : BoundedWeightedCochain ℂ) (a n : ℤ)
    (z : ℂ) (x : ((restrict (algebraMap K ℂ) D).weighted.cohomologyWeight n).step a) :
    (scalarWeightedCounit (K:=K) D).cohomologyLinear n
      (scalarCohomologyWeightLift (restrict (algebraMap K ℂ) D) a n z x).val =
    z • (mappedCohomologyIso (ModuleCat.restrictScalars (algebraMap K ℂ)) D.weighted.complex n).hom x.val := by
  let C := restrict (algebraMap K ℂ) D
  let y := scalarCohomologyWeightLift C a n z x
  let Φ := mappedCohomologyIso (ModuleCat.extendScalars (algebraMap K ℂ)) C.weighted.complex n
  let ΦR := mappedCohomologyIso (ModuleCat.restrictScalars (algebraMap K ℂ)) D.weighted.complex n
  let T := NativeScalarExtension.tensorEquiv (S:=ℂ) (C.weighted.complex.homology n)
  let ε := (ModuleCat.extendRestrictScalarsAdj (algebraMap K ℂ)).counit.app (D.weighted.complex.homology n)
  have hy : Φ.hom y.val = T.symm (z ⊗ₜ[K] x.val) := by
    apply T.injective
    exact ((scalarCohomologyTensorEquiv C n).apply_symm_apply (z ⊗ₜ[K] x.val)).trans
      (T.apply_symm_apply (z ⊗ₜ[K] x.val)).symm
  have hp := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
    (coefficientCounit_cohomology (algebraMap K ℂ)
      (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat K ℂ)) (forget.obj D) n)) y.val
  have hm : ε ((ModuleCat.extendScalars (algebraMap K ℂ)).map ΦR.hom (Φ.hom y.val)) =
      z • ΦR.hom x.val := by
    exact (congrArg (fun w => ε ((ModuleCat.extendScalars (algebraMap K ℂ)).map ΦR.hom w)) hy).trans
      (NativeScalarExtension.moduleAdjoint_tensorEquiv_symm_tmul ΦR.hom z x.val)
  have hc := congrArg (fun f : (scalarComplex C).weighted.complex.homology n →ₗ[ℂ]
      D.weighted.complex.homology n => f y.val)
    ((scalarWeightedCounit (K:=K) D).cohomologyLinear_eq_homologyMap n)
  exact hc.trans (hp.trans hm)

end CodexAIGC.MixedHodge.BoundedWeightedCochain