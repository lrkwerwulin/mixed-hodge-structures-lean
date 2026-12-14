import CodexAIGCNativeSheafFilteredMorphismData

/-! Actual: F preservation on genuine native hypercohomology
is derived from the actual filtered subcomplex square. No strictness or
cohomological preservation is included as an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory NativeModuleSheaves NativeSheafCoefficients
variable {X : TopCat}
namespace SingleFilteredMap
variable {C D : SingleFilteredSheafComplex (X := X)}

def boundedHodgeMap (f : SingleFilteredMap C D) (p : ℤ) :
    boundedHodgeStep C.source C.hodge p ⟶ boundedHodgeStep D.source D.hodge p :=
  ObjectProperty.homMk (f.hodgeMap p)

lemma boundedHodgeMap_square (f : SingleFilteredMap C D) (p : ℤ) :
    f.boundedHodgeMap p ≫ hodgeInclusion D.source D.hodge p =
      hodgeInclusion C.source C.hodge p ≫ f.chainMap := by
  apply ObjectProperty.hom_ext
  exact f.comm p

def cohomologyLinearMap (f : SingleFilteredMap C D) (n : ℤ) :=
  ((hypercohomologyComparisonFunctor X ℂ n).map f.chainMap).hom

lemma cohomologyLinearMap_preserves (f : SingleFilteredMap C D) (n p : ℤ) :
    ((C.hypercohomologyHodge n).step p).map (f.cohomologyLinearMap n) ≤
      (D.hypercohomologyHodge n).step p := by
  rintro y ⟨x, hx, rfl⟩
  rcases hx with ⟨z, rfl⟩
  let H := hypercohomologyComparisonFunctor X ℂ n
  refine ⟨(H.map (f.boundedHodgeMap p)).hom z, ?_⟩
  change (H.map (hodgeInclusion D.source D.hodge p)).hom
      ((H.map (f.boundedHodgeMap p)).hom z) =
    (H.map f.chainMap).hom ((H.map (hodgeInclusion C.source C.hodge p)).hom z)
  have h := congrArg H.map (f.boundedHodgeMap_square p)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h
  exact congrArg (fun t => t.hom z) h
end SingleFilteredMap
end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
