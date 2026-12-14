import CodexAIGCGenericScalarGradedCohomologyNaturality
import CodexAIGCGenericCohomologyWeightGradedFunctor

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

def scalarCohomologyGradedNativeEquiv (C : BoundedWeightedCochain K) (a n : ℤ) :
    ((scalarComplex C).weighted.cohomologyWeight n).Graded a ≃ₗ[ℂ]
      (ModuleCat.extendScalars (algebraMap K ℂ)).obj
        (ModuleCat.of K ((C.weighted.cohomologyWeight n).Graded a)) :=
  (scalarCohomologyGradedEquiv C a n).trans
    (NativeScalarExtension.tensorEquiv (S:=ℂ)
      (ModuleCat.of K ((C.weighted.cohomologyWeight n).Graded a))).symm

def scalarCohomologyGradedNatIso (a n : ℤ) :
    scalarWeightedFunctor (K:=K) ⋙ cohomologyWeightGradedFunctor a n ≅
      cohomologyWeightGradedFunctor a n ⋙ ModuleCat.extendScalars (algebraMap K ℂ) :=
  NatIso.ofComponents (fun C => (scalarCohomologyGradedNativeEquiv C a n).toModuleIso) (by
    intro C D g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let TC := NativeScalarExtension.tensorEquiv (S:=ℂ)
      (ModuleCat.of K ((C.weighted.cohomologyWeight n).Graded a))
    let TD := NativeScalarExtension.tensorEquiv (S:=ℂ)
      (ModuleCat.of K ((D.weighted.cohomologyWeight n).Graded a))
    apply TD.injective
    have hSC := congrArg ModuleCat.Hom.hom
      (cohomologyWeightGradedFunctor_map (scalarWeightedMap g) a n)
    have hK := congrArg ModuleCat.Hom.hom (cohomologyWeightGradedFunctor_map g a n)
    have hc : TC (scalarCohomologyGradedNativeEquiv C a n x) = scalarCohomologyGradedEquiv C a n x :=
      TC.apply_symm_apply _
    have hleft := congrArg (fun f : ((scalarComplex C).weighted.cohomologyWeight n).Graded a →ₗ[ℂ]
        ((scalarComplex D).weighted.cohomologyWeight n).Graded a =>
        TD (scalarCohomologyGradedNativeEquiv D a n (f x))) hSC
    have hd : TD (scalarCohomologyGradedNativeEquiv D a n
        ((scalarWeightedMap g).cohomologyGradedMap a n x)) =
        scalarCohomologyGradedEquiv D a n ((scalarWeightedMap g).cohomologyGradedMap a n x) :=
      TD.apply_symm_apply _
    have hn := NativeScalarExtension.tensorEquiv_naturality (S:=ℂ)
      ((cohomologyWeightGradedFunctor a n).map g) (scalarCohomologyGradedNativeEquiv C a n x)
    have hb := congrArg (fun f : (C.weighted.cohomologyWeight n).Graded a →ₗ[K]
        (D.weighted.cohomologyWeight n).Graded a =>
        f.baseChange ℂ (TC (scalarCohomologyGradedNativeEquiv C a n x))) hK
    have hright := hn.trans (hb.trans (congrArg ((g.cohomologyGradedMap a n).baseChange ℂ) hc))
    exact (hleft.trans hd).trans ((scalarCohomologyGradedEquiv_naturality g a n x).trans hright.symm))

end CodexAIGC.MixedHodge.BoundedWeightedCochain