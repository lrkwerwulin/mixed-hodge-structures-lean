import CodexAIGCNormalizedMixedCone
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory Complexification HomologicalComplex
namespace FilteredRationalCochainComplex

/-- Forget W without changing the actual rational complex or its actual complex F. -/
def hodgeOnly (C : FilteredRationalCochainComplex.{u}) : HodgeFilteredRationalCochainComplex.{u} where
  complex := C.complex
  hodge := C.hodge
  hodge_preserves := C.hodge_preserves

/-- The weight shift required on a mixed Hodge complex K[1]. -/
def shiftedWeight (C : FilteredRationalCochainComplex.{u}) (i : ℤ) :
    IncreasingFiltration ℚ ((C.complex⟦(1:ℤ)⟧).X i) where
  step m := (C.weight (i+1)).step (m-1)
  monotone := fun _ _ h => (C.weight (i+1)).monotone (by omega)
  bounded := by
    obtain ⟨a,b,ha,hb⟩ := (C.weight (i+1)).bounded
    refine ⟨a+1,b+1,?_,?_⟩
    · simpa only [show a+1-1=a from by omega] using ha
    · simpa only [show b+1-1=b from by omega] using hb

/-- Actual shifted rational complex with W_m K[1]^i=W_(m-1) K^(i+1). -/
def mixedShiftOne (C : FilteredRationalCochainComplex.{u}) : FilteredRationalCochainComplex.{u} where
  complex := C.complex⟦(1:ℤ)⟧
  weight := C.shiftedWeight
  hodge := C.hodgeOnly.shiftOne.hodge
  hodge_preserves := C.hodgeOnly.shiftOne.hodge_preserves
  weight_preserves := by
    intro i j m
    rintro z ⟨x,hx,rfl⟩
    have hn : ((C.complex⟦(1:ℤ)⟧).d i j).hom = -(C.complex.d (i+1) (j+1)).hom := by
      simp [CochainComplex.shiftFunctor_obj_d',show (1:ℤ).negOnePow=(-1) from rfl,Units.smul_def]
    erw [hn,LinearMap.neg_apply]
    exact Submodule.neg_mem _ (C.weight_preserves (i+1) (j+1) (m-1) ⟨x,hx,rfl⟩)

 theorem mixedShiftOne_gradedDifferential (C : FilteredRationalCochainComplex.{u})
    (m i j : ℤ) :
    C.mixedShiftOne.gradedDifferential m i j = -C.gradedDifferential (m-1) (i+1) (j+1) := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := ((C.weight (i+1)).gradedDenominator (m-1)).mkQ_surjective x
  change C.mixedShiftOne.gradedDifferential m i j (gradedClass _ _ v) =
    -(C.gradedDifferential (m-1) (i+1) (j+1) (gradedClass _ _ v))
  erw [gradedDifferential_class,gradedDifferential_class]
  erw [← map_neg]
  apply congrArg (gradedClass _ _)
  apply Subtype.ext
  simp [mixedShiftOne,numeratorMap,map_neg]

/-- Actual GrW_m(K[1]) is the shifted actual GrW_(m-1) K. -/
def mixedShiftOneGradedIso (C : FilteredRationalCochainComplex.{u}) (m : ℤ) :
    C.mixedShiftOne.weightGraded m ≅ (C.weightGraded (m-1))⟦(1:ℤ)⟧ :=
  Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    simp only [CochainComplex.shiftFunctor_obj_d',
      show (1:ℤ).negOnePow=(-1) from rfl,Units.smul_def,Units.val_neg,Units.val_one,neg_one_zsmul]
    apply ModuleCat.hom_ext
    exact (C.mixedShiftOne_gradedDifferential m i j).symm)

/-- This actual graded shift identification preserves the induced complex F. -/
def mixedShiftOneGradedHodgeIso (C : FilteredRationalCochainComplex.{u}) (m : ℤ) :
    HodgeFilteredRationalCochainComplex.Iso (C.mixedShiftOne.weightGradedHodgeFiltered m)
      (C.weightGradedHodgeFiltered (m-1)).shiftOne where
  complexIso := C.mixedShiftOneGradedIso m
  hodge_step := by
    intro i p
    change (C.gradedHodge (m-1) (i+1)).step p =
      ((C.gradedHodge (m-1) (i+1)).step p).comap (LinearMap.id.baseChange ℂ)
    rw [LinearMap.baseChange_id,Submodule.comap_id]
end FilteredRationalCochainComplex
namespace NormalizedRationalMixedHodgeComplex
open FilteredRationalCochainComplex

 theorem mixedShiftOneGraded_isRationalHodgeComplex
    (H : NormalizedRationalMixedHodgeComplex.{u}) (m : ℤ) :
    IsRationalHodgeComplex m (H.filtered.mixedShiftOne.weightGradedHodgeFiltered m) := by
  have h := HodgeFilteredRationalCochainComplex.shiftOne_isRationalHodgeComplex
    (H.filtered.weightGradedHodgeFiltered (m-1)) (m-1)
      (H.weightGradedHodgeComplex (m-1)).isHodgeComplex
  have h' : IsRationalHodgeComplex m (H.filtered.weightGradedHodgeFiltered (m-1)).shiftOne := by
    convert h using 1; omega
  exact (H.filtered.mixedShiftOneGradedHodgeIso m).symm.isRationalHodgeComplex m h'

/-- Actual normalized MHC shift; W is shifted as well as cochain degree. -/
def mixedShiftOne (H : NormalizedRationalMixedHodgeComplex.{u}) :
    NormalizedRationalMixedHodgeComplex.{u} where
  filtered := H.filtered.mixedShiftOne
  bounded_below := by
    obtain ⟨N,hN⟩ := H.bounded_below
    letI := hN
    exact ⟨N-1,H.filtered.complex.isStrictlyGE_shift N 1 (N-1) (by omega)⟩
  finite_cohomology := H.filtered.mixedShiftOne.cohomology_finiteDimensional_of_gradedCohomology
    (fun m n => (H.mixedShiftOneGraded_isRationalHodgeComplex m).finite_cohomology n)
  graded_finite_cohomology := fun m n =>
    (H.mixedShiftOneGraded_isRationalHodgeComplex m).finite_cohomology n
  graded_strict_differential := fun m i p =>
    (H.mixedShiftOneGraded_isRationalHodgeComplex m).strict_differential i p
  graded_pure_cohomology := fun m n =>
    (H.mixedShiftOneGraded_isRationalHodgeComplex m).pure_cohomology n

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge




