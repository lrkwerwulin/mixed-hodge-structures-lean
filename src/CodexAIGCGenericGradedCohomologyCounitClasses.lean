import CodexAIGCGenericCohomologyCounitGenerators
import CodexAIGCGenericCohomologyGradedRestrictionClasses

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarWeightedCounit_gradedCohomology_weightLift (D : BoundedWeightedCochain ℂ) (a n : ℤ)
    (z : ℂ) (x : ((restrict (algebraMap K ℂ) D).weighted.cohomologyWeight n).step a) :
    (scalarWeightedCounit (K:=K) D).cohomologyGradedMap a n
      (gradedClass _ _ (scalarCohomologyWeightLift (restrict (algebraMap K ℂ) D) a n z x)) =
    z • restrictedCohomologyWeightGradedHom (algebraMap K ℂ) D a n (gradedClass _ _ x) := by
  let C := restrict (algebraMap K ℂ) D
  let u := scalarCohomologyWeightLift C a n z x
  let y : (D.weighted.cohomologyWeight n).step a :=
    restrictedCohomologyNumeratorMap (algebraMap K ℂ) D a n x
  let v : (D.weighted.cohomologyWeight n).step a :=
    ⟨(scalarWeightedCounit (K:=K) D).cohomologyLinear n u.val,
      (scalarWeightedCounit (K:=K) D).cohomologyLinear_preserves_weight n a ⟨u.val,u.property,rfl⟩⟩
  have hv : v = z • y :=
    Subtype.ext (scalarWeightedCounit_cohomology_weightLift D a n z x)
  have hc : (scalarWeightedCounit (K:=K) D).cohomologyGradedMap a n (gradedClass _ _ u) =
      gradedClass ((D.weighted.cohomologyWeight n).step a)
        ((D.weighted.cohomologyWeight n).step (a-1)) v := rfl
  have hr : restrictedCohomologyWeightGradedHom (algebraMap K ℂ) D a n (gradedClass _ _ x) =
      gradedClass ((D.weighted.cohomologyWeight n).step a)
        ((D.weighted.cohomologyWeight n).step (a-1)) y := by
    exact congrArg (fun f => f.hom (gradedClass _ _ x))
      (restrictedCohomologyWeightGradedHom_eq (algebraMap K ℂ) D a n)
  exact hc.trans ((congrArg (gradedClass ((D.weighted.cohomologyWeight n).step a)
      ((D.weighted.cohomologyWeight n).step (a-1))) hv).trans
    (((gradedClass ((D.weighted.cohomologyWeight n).step a)
      ((D.weighted.cohomologyWeight n).step (a-1))).map_smul z y).trans (congrArg (z • ·) hr.symm)))

end CodexAIGC.MixedHodge.BoundedWeightedCochain