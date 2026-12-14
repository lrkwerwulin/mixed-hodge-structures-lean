import CodexAIGCHodgeComplexProduct
import CodexAIGCSpectralFiniteness
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory Complexification HomologicalComplex
namespace FilteredRationalCochainComplex
variable {K L : FilteredRationalCochainComplex.{u}}

theorem mixedConeGradedHodgeIso_naturality (f : Map K L) (m i : ℤ) :
    (HodgeFilteredRationalCochainComplex.productComplexCoordinates
      (K.weightGradedHodgeFiltered (m-1)).shiftOne (L.weightGradedHodgeFiltered m) i).toLinearMap.comp
      ((mixedConeGradedXIso f m i).hom.hom.baseChange ℂ) =
        (mixedConeComplexGradedEquiv f m i).toLinearMap := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z x =>
    erw [LinearMap.comp_apply,LinearMap.baseChange_tmul]
    change (z ⊗ₜ[ℚ] (biprodCoordinates ((K.weightGraded (m-1))⟦(1:ℤ)⟧) (L.weightGraded m) i
        ((mixedConeGradedXIso f m i).hom.hom x)).1,
      z ⊗ₜ[ℚ] (biprodCoordinates ((K.weightGraded (m-1))⟦(1:ℤ)⟧) (L.weightGraded m) i
        ((mixedConeGradedXIso f m i).hom.hom x)).2) = _
    rw [mixedConeGradedXIso_coordinates]
    rfl
  | add x y hx hy => simp only [map_add,hx,hy]

/-- Graded cone splitting as an actual Hodge-filtered complex isomorphism. -/
def mixedConeGradedHodgeIso (f : Map K L) (m : ℤ) :
    HodgeFilteredRationalCochainComplex.Iso
      ((mixedCone f).weightGradedHodgeFiltered m)
      ((K.weightGradedHodgeFiltered (m-1)).shiftOne.product (L.weightGradedHodgeFiltered m)) where
  complexIso := mixedConeGradedIso f m
  hodge_step := by
    intro i p
    change ((mixedCone f).gradedHodge m i).step p =
      ((((K.gradedHodge (m-1) (i+1)).step p).prod ((L.gradedHodge m i).step p)).comap
        (HodgeFilteredRationalCochainComplex.productComplexCoordinates
          (K.weightGradedHodgeFiltered (m-1)).shiftOne (L.weightGradedHodgeFiltered m) i).toLinearMap).comap ((mixedConeGradedXIso f m i).hom.hom.baseChange ℂ)
    rw [← Submodule.comap_comp,mixedConeGradedHodgeIso_naturality,mixedConeGradedHodge_step]

end FilteredRationalCochainComplex
namespace NormalizedRationalMixedHodgeComplex
open FilteredRationalCochainComplex

/-- The weight-graded cone is a Hodge complex, derived from the two input Hodge
complexes and the actual shifted graded splitting, rather than assumed. -/
theorem mixedConeGraded_isRationalHodgeComplex
    (H J : NormalizedRationalMixedHodgeComplex.{u}) (f : Map H.filtered J.filtered) (m : ℤ) :
    IsRationalHodgeComplex m ((mixedCone f).weightGradedHodgeFiltered m) := by
  have hK := HodgeFilteredRationalCochainComplex.shiftOne_isRationalHodgeComplex
    (H.filtered.weightGradedHodgeFiltered (m-1)) (m-1)
      (H.weightGradedHodgeComplex (m-1)).isHodgeComplex
  have hK' : IsRationalHodgeComplex m (H.filtered.weightGradedHodgeFiltered (m-1)).shiftOne := by
    convert hK using 1; omega
  have hP := HodgeFilteredRationalCochainComplex.product_isRationalHodgeComplex
    (H.filtered.weightGradedHodgeFiltered (m-1)).shiftOne
    (J.filtered.weightGradedHodgeFiltered m) m hK' (J.weightGradedHodgeComplex m).isHodgeComplex
  exact (mixedConeGradedHodgeIso f m).symm.isRationalHodgeComplex m hP

 theorem mixedCone_boundedBelow (H J : NormalizedRationalMixedHodgeComplex.{u})
    (f : Map H.filtered J.filtered) : ∃ N : ℤ, (mixedCone f).complex.IsStrictlyGE N := by
  obtain ⟨N,hN⟩ := H.bounded_below
  obtain ⟨M,hM⟩ := J.bounded_below
  letI := hN
  letI := hM
  refine ⟨min (N-1) M,((mixedCone f).complex.isStrictlyGE_iff _).mpr ?_⟩
  intro i hi
  apply (CochainComplex.mappingCone.isZero_X_iff f.chainMap i).mpr
  exact ⟨H.filtered.complex.isZero_of_isStrictlyGE N (i+1) (by omega),
    J.filtered.complex.isZero_of_isStrictlyGE M i (by omega)⟩

/-- Proposition 3.22 in the rational identity-comparison subcase. This uses the
actual mathlib mapping cone. Its graded purity, differential strictness and
finite total cohomology are all derived from the inputs. -/
def mixedCone (H J : NormalizedRationalMixedHodgeComplex.{u})
    (f : Map H.filtered J.filtered) : NormalizedRationalMixedHodgeComplex.{u} where
  filtered := FilteredRationalCochainComplex.mixedCone f
  bounded_below := H.mixedCone_boundedBelow J f
  finite_cohomology :=
    (FilteredRationalCochainComplex.mixedCone f).cohomology_finiteDimensional_of_gradedCohomology
      (fun m n => (H.mixedConeGraded_isRationalHodgeComplex J f m).finite_cohomology n)
  graded_finite_cohomology := fun m n =>
    (H.mixedConeGraded_isRationalHodgeComplex J f m).finite_cohomology n
  graded_strict_differential := fun m i p =>
    (H.mixedConeGraded_isRationalHodgeComplex J f m).strict_differential i p
  graded_pure_cohomology := fun m n =>
    (H.mixedConeGraded_isRationalHodgeComplex J f m).pure_cohomology n
end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge


