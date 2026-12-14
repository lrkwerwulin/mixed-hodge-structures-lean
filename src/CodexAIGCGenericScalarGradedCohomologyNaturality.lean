import CodexAIGCGenericScalarCohomologyNumeratorNaturality

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarCohomologyGradedEquiv_naturality {C D : BoundedWeightedCochain K}
    (g : C ⟶ D) (a n : ℤ) (x : ((scalarComplex C).weighted.cohomologyWeight n).Graded a) :
    scalarCohomologyGradedEquiv D a n ((scalarWeightedMap g).cohomologyGradedMap a n x) =
      (g.cohomologyGradedMap a n).baseChange ℂ (scalarCohomologyGradedEquiv C a n x) := by
  obtain ⟨v,rfl⟩ := (relativeSubspace
    (((scalarComplex C).weighted.cohomologyWeight n).step a)
    (((scalarComplex C).weighted.cohomologyWeight n).step (a-1))).mkQ_surjective x
  let y : ((scalarComplex D).weighted.cohomologyWeight n).step a :=
    ⟨(scalarWeightedMap g).cohomologyLinear n v.val,
      (scalarWeightedMap g).cohomologyLinear_preserves_weight n a ⟨v.val,v.property,rfl⟩⟩
  have hc : (scalarWeightedMap g).cohomologyGradedMap a n (gradedClass _ _ v) =
      gradedClass _ _ y := rfl
  have hl := (congrArg (scalarCohomologyGradedEquiv D a n) hc).trans
    (scalarCohomologyGradedEquiv_class D a n y)
  have hr := congrArg ((g.cohomologyGradedMap a n).baseChange ℂ)
    (scalarCohomologyGradedEquiv_class C a n v)
  have hn := LinearMap.congr_fun (FieldAmbientGraded.complexGradedMap_naturality
    ((C.weighted.cohomologyWeight n).step a) ((C.weighted.cohomologyWeight n).step (a-1))
    ((D.weighted.cohomologyWeight n).step a) ((D.weighted.cohomologyWeight n).step (a-1))
    (g.cohomologyLinear n)
    (fun z hz => g.cohomologyLinear_preserves_weight n a ⟨z,hz,rfl⟩)
    (fun z hz => g.cohomologyLinear_preserves_weight n (a-1) ⟨z,hz,rfl⟩))
    (scalarCohomologyNumeratorEquiv C a n v)
  have hd := scalarCohomologyNumeratorEquiv_naturality g a n v
  exact hl.trans ((congrArg (FieldAmbientGraded.complexGradedProjection
    ((D.weighted.cohomologyWeight n).step a) ((D.weighted.cohomologyWeight n).step (a-1))) hd).trans (hn.symm.trans hr.symm))

end CodexAIGC.MixedHodge.BoundedWeightedCochain