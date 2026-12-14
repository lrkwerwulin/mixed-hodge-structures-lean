import CodexAIGCCoefficientCohomologyCounitCoherence

/-! Actual: cohomology of a genuine scalar-adjoint chain
map is its module-adjoint on cohomology through the canonical exact
extension/restriction comparisons. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory Comparison
variable {R S : Type} [CommRing R] [CommRing S]

lemma scalarAdjointChainMap_cohomology
    (f : R →+* S) (hf : f.Flat)
    (P : BoundedCochain (ModuleCat R)) (Q : BoundedCochain (ModuleCat S))
    (k : P ⟶ (restrictBoundedCochain f).obj Q) (n : ℤ) :
    letI := extendScalars_preservesHomology f hf
    (mappedCohomologyIso (ModuleCat.extendScalars f) P.complex n).inv ≫
        HomologicalComplex.homologyMap
          ((extendBoundedCochain f).map k ≫ coefficientCounit f Q) n =
      ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm
        (HomologicalComplex.homologyMap k n ≫
          (mappedCohomologyIso (ModuleCat.restrictScalars f) Q.complex n).hom) := by
  letI := extendScalars_preservesHomology f hf
  have h := mappedCohomologyIso_naturality (ModuleCat.extendScalars f) k n
  have hi := congrArg (fun t =>
    (mappedCohomologyIso (ModuleCat.extendScalars f) P.complex n).inv ≫ t) h
  simp only [Iso.inv_hom_id_assoc] at hi
  rw [HomologicalComplex.homologyMap_comp, coefficientCounit_cohomology f hf Q n]
  have hc := congrArg (fun t => t ≫ (ModuleCat.extendScalars f).map
    (mappedCohomologyIso (ModuleCat.restrictScalars f) Q.complex n).hom ≫
    (ModuleCat.extendRestrictScalarsAdj f).counit.app (Q.complex.homology n)) hi
  simp only [Category.assoc] at hc
  calc
    _ = (ModuleCat.extendScalars f).map (HomologicalComplex.homologyMap k n) ≫
        (ModuleCat.extendScalars f).map
          (mappedCohomologyIso (ModuleCat.restrictScalars f) Q.complex n).hom ≫
        (ModuleCat.extendRestrictScalarsAdj f).counit.app (Q.complex.homology n) := by
      convert hc using 1; rfl
    _ = _ := by simp only [← Functor.map_comp_assoc, Adjunction.homEquiv_counit]

end CodexAIGC.MixedHodge.NativeSheafCoefficients



