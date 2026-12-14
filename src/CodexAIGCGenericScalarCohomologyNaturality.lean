import CodexAIGCGenericScalarCohomologyClasses
import CodexAIGCFieldAmbientGradedNaturality
import CodexAIGCGenericHomologyComparison
import CodexAIGCGenericWeightedScalarFunctor

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
local instance scalarNaturalityCohomologyPreserves :
    (ModuleCat.extendScalars (algebraMap K ℂ)).PreservesHomology :=
  Comparison.extendScalars_preservesHomology (algebraMap K ℂ)
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat K ℂ))

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarCohomologyTensorEquiv_naturality {C D : BoundedWeightedCochain K}
    (g : C ⟶ D) (n : ℤ) (x : (scalarComplex C).weighted.complex.homology n) :
    scalarCohomologyTensorEquiv D n ((scalarWeightedMap g).cohomologyLinear n x) =
      (g.cohomologyLinear n).baseChange ℂ (scalarCohomologyTensorEquiv C n x) := by
  let E := ModuleCat.extendScalars (algebraMap K ℂ)
  let ΦC := mappedCohomologyIso E C.weighted.complex n
  let ΦD := mappedCohomologyIso E D.weighted.complex n
  let TC := NativeScalarExtension.tensorEquiv (S:=ℂ) (C.weighted.complex.homology n)
  let TD := NativeScalarExtension.tensorEquiv (S:=ℂ) (D.weighted.complex.homology n)
  have h := LinearMap.congr_fun
    (ModuleCat.hom_ext_iff.mp (mappedCohomologyIso_naturality E g.chainMap n)) x
  have ht := congrArg TD h
  have hn := NativeScalarExtension.tensorEquiv_naturality (S:=ℂ)
    (HomologicalComplex.homologyMap g.chainMap n) (ΦC.hom x)
  have hb := congrArg (fun f : C.weighted.complex.homology n →ₗ[K] D.weighted.complex.homology n =>
    f.baseChange ℂ (TC (ΦC.hom x))) (g.cohomologyLinear_eq_homologyMap n).symm
  have hc := congrArg (fun f : (scalarComplex C).weighted.complex.homology n →ₗ[ℂ]
      (scalarComplex D).weighted.complex.homology n => TD (ΦD.hom (f x)))
    ((scalarWeightedMap g).cohomologyLinear_eq_homologyMap n)
  exact hc.trans (ht.trans (hn.trans hb))

end CodexAIGC.MixedHodge.BoundedWeightedCochain