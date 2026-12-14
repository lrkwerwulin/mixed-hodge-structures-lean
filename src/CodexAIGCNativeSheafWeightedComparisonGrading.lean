import CodexAIGCNativeSheafWeightedRestrictionDictionary
import CodexAIGCNativeSheafComparisonHypercohomologyMate
import CodexAIGCComparisonMappedRealization
import CodexAIGCComparisonAppendArrow

/-! Prepared, unverified: a genuine raw filtered source-linear sheaf
comparison induces the actual unfiltered GrW comparison, using the proved
restriction/cokernel isomorphism and retaining its full zigzag data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory CategoryTheory.Limits NativeModuleSheaves NativeSheafCoefficients Comparison
variable {R S : Type} [CommRing R] [CommRing S] {X : TopCat}

def weightedGradedPlus (C : BoundedFiltered R X) (a : ℤ) :
    CochainComplex.Plus (ModuleSheaf R X) :=
  ⟨C.weight.graded a, by
    obtain ⟨d,hd⟩ := C.boundedBelow
    letI := hd
    exact ⟨d, graded_isStrictlyGE C a d⟩⟩

def weightedGradedPlusFunctor (a : ℤ) :
    BoundedFiltered R X ⥤ CochainComplex.Plus (ModuleSheaf R X) where
  obj C := weightedGradedPlus C a
  map g := ObjectProperty.homMk (g.gradedMap a)
  map_id C := by
    apply ObjectProperty.hom_ext
    exact (gradedFunctor R X a).map_id C
  map_comp g h := by
    apply ObjectProperty.hom_ext
    exact (gradedFunctor R X a).map_comp g h

lemma weightedGradedPlusFunctor_filteredQuasiIso (a : ℤ)
    {C D : BoundedFiltered R X} (g : C ⟶ D) (hg : FilteredQuasiIso R X g) :
    (CochainComplex.Plus.quasiIso (ModuleSheaf R X))
      ((weightedGradedPlusFunctor a).map g) := hg a

abbrev SourceLinearWeightedSheafComparison (f : R →+* S)
    (C : BoundedFiltered R X) (D : BoundedFiltered S X) :=
  Comparison.PseudoMorphism (fun {_ _} g => FilteredQuasiIso R X g) C (D.restrictCoefficients f)

def SourceLinearWeightedSheafComparison.graded
    {f : R →+* S} {C : BoundedFiltered R X} {D : BoundedFiltered S X}
    (p : SourceLinearWeightedSheafComparison f C D) (a : ℤ) :
    SourceLinearSheafComparison X f (weightedGradedPlus C a) (weightedGradedPlus D a) := by
  let E := D.restrictCoefficientsGradedIso f a
  let e : weightedGradedPlus (D.restrictCoefficients f) a ≅
      restrictPlus X f (weightedGradedPlus D a) := {
    hom := ObjectProperty.homMk E.hom
    inv := ObjectProperty.homMk E.inv
    hom_inv_id := by apply ObjectProperty.hom_ext; exact E.hom_inv_id
    inv_hom_id := by apply ObjectProperty.hom_ext; exact E.inv_hom_id }
  exact (p.map (weightedGradedPlusFunctor a)
    (weightedGradedPlusFunctor_filteredQuasiIso a)).postcompose e.hom (by
      change QuasiIso E.hom
      infer_instance)

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData