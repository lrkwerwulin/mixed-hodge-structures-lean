import CodexAIGCFilteredCohomologyMaps
import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-! Normalized rational Hodge complexes: the complex comparison is actual
scalar extension with identity comparison. This is a subcase of book 2.32 and
3.13; general pseudo-morphisms and sheaf versions are not represented here.
Strictness of d is the defining Hodge-complex axiom of 2.32. Graded purity is
the defining mixed-Hodge-complex axiom of 3.13. Purity of the cohomology of a
mixed Hodge complex is NOT an axiom or field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory Complexification

structure HodgeFilteredRationalCochainComplex where
  complex : CochainComplex (ModuleCat.{u} ℚ) ℤ
  hodge : ∀ i : ℤ, DecreasingFiltration ℂ (Carrier (complex.X i))
  hodge_preserves : ∀ i j : ℤ,
    (hodge i).Preserves (hodge j) ((complex.d i j).hom.baseChange ℂ)

namespace HodgeFilteredRationalCochainComplex

/-- The auxiliary weight filtration is concentrated at zero and has no role
in the Hodge-complex axioms or induced cohomology Hodge filtration. -/
def toDoubleFiltered (C : HodgeFilteredRationalCochainComplex.{u}) :
    FilteredRationalCochainComplex.{u} where
  complex := C.complex
  hodge := C.hodge
  hodge_preserves := C.hodge_preserves
  weight i := IncreasingFiltration.concentrated 0
  weight_preserves := by
    intro i j a
    by_cases ha : a < 0 <;> simp [IncreasingFiltration.concentrated,ha]

def cohomologyHodge (C : HodgeFilteredRationalCochainComplex.{u}) (n : ℤ) :
    DecreasingFiltration ℂ (Carrier (C.complex.homology n)) :=
  C.toDoubleFiltered.cohomologyHodge n

structure Map (C D : HodgeFilteredRationalCochainComplex.{u}) where
  chainMap : C.complex ⟶ D.complex
  hodge_preserves : ∀ i : ℤ,
    (C.hodge i).Preserves (D.hodge i) ((chainMap.f i).hom.baseChange ℂ)

namespace Map
variable {C D E : HodgeFilteredRationalCochainComplex.{u}}

def toDoubleFilteredMap (f : Map C D) :
    FilteredRationalCochainComplex.Map C.toDoubleFiltered D.toDoubleFiltered where
  chainMap := f.chainMap
  hodge_preserves := f.hodge_preserves
  weight_preserves := by
    intro i a
    by_cases ha : a < 0 <;> simp [toDoubleFiltered,IncreasingFiltration.concentrated,ha]

def cohomologyLinear (f : Map C D) (n : ℤ) :
    C.complex.homology n →ₗ[ℚ] D.complex.homology n :=
  f.toDoubleFilteredMap.cohomologyLinear n

theorem cohomologyLinear_preserves_hodge (f : Map C D) (n : ℤ) :
    (C.cohomologyHodge n).Preserves (D.cohomologyHodge n)
      ((f.cohomologyLinear n).baseChange ℂ) :=
  f.toDoubleFilteredMap.cohomologyLinear_preserves_hodge n

end Map
end HodgeFilteredRationalCochainComplex

/-- Definition 2.32 in the rational, identity-comparison subcase. -/
structure IsRationalHodgeComplex (m : ℤ) (C : HodgeFilteredRationalCochainComplex.{u}) : Prop where
  bounded_below : ∃ N : ℤ, C.complex.IsStrictlyGE N
  finite_cohomology : ∀ n : ℤ, FiniteDimensional ℚ (C.complex.homology n)
  strict_differential : ∀ i p : ℤ,
    FilteredLinearMap.Strict ((C.complex.d i (i+1)).hom.baseChange ℂ)
      ((C.hodge i).step p) ((C.hodge (i+1)).step p)
  pure_cohomology : ∀ n : ℤ, IsPure (m+n) (C.cohomologyHodge n)

structure RationalHodgeComplex (m : ℤ) where
  filtered : HodgeFilteredRationalCochainComplex.{u}
  isHodgeComplex : IsRationalHodgeComplex m filtered

namespace RationalHodgeComplex
variable {m : ℤ}

instance cohomology_finiteDimensional (H : RationalHodgeComplex.{u} m) (n : ℤ) :
    FiniteDimensional ℚ (H.filtered.complex.homology n) :=
  H.isHodgeComplex.finite_cohomology n

def cohomologyPure (H : RationalHodgeComplex.{u} m) (n : ℤ) :
    PureHodgeStructure (H.filtered.complex.homology n) (m+n) where
  hodge := H.filtered.cohomologyHodge n
  opposed := H.isHodgeComplex.pure_cohomology n

def cohomologyPureMorphism {H J : RationalHodgeComplex.{u} m}
    (f : HodgeFilteredRationalCochainComplex.Map H.filtered J.filtered) (n : ℤ) :
    PureHodgeMorphism (H.cohomologyPure n) (J.cohomologyPure n) where
  linear := f.cohomologyLinear n
  preserves := f.cohomologyLinear_preserves_hodge n

end RationalHodgeComplex

namespace FilteredRationalCochainComplex

def weightGradedHodgeFiltered (C : FilteredRationalCochainComplex.{u}) (m : ℤ) :
    HodgeFilteredRationalCochainComplex.{u} where
  complex := C.weightGraded m
  hodge := C.gradedHodge m
  hodge_preserves := C.gradedDifferential_preserves_hodge m

theorem weightGraded_isStrictlyGE (C : FilteredRationalCochainComplex.{u})
    (m N : ℤ) (hC : C.complex.IsStrictlyGE N) :
    (C.weightGraded m).IsStrictlyGE N := by
  letI := hC
  apply (C.weightGraded m).isStrictlyGE_iff N |>.mpr
  intro i hi
  letI : Subsingleton (C.complex.X i) :=
    ModuleCat.subsingleton_of_isZero (C.complex.isZero_of_isStrictlyGE N i hi)
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun x y => ?_⟩
  obtain ⟨v,rfl⟩ := ((C.weight i).gradedDenominator m).mkQ_surjective x
  obtain ⟨w,rfl⟩ := ((C.weight i).gradedDenominator m).mkQ_surjective y
  have h : v=w := Subsingleton.elim _ _
  rw [h]

end FilteredRationalCochainComplex

/-- Definition 3.13 with Q coefficients and identity comparison. The weight
filtration on total cohomology becoming mixed is a theorem still to prove. -/
structure NormalizedRationalMixedHodgeComplex where
  filtered : FilteredRationalCochainComplex.{u}
  bounded_below : ∃ N : ℤ, filtered.complex.IsStrictlyGE N
  finite_cohomology : ∀ n : ℤ, FiniteDimensional ℚ (filtered.complex.homology n)
  graded_finite_cohomology : ∀ m n : ℤ, FiniteDimensional ℚ ((filtered.weightGraded m).homology n)
  graded_strict_differential : ∀ m i p : ℤ,
    FilteredLinearMap.Strict ((filtered.gradedDifferential m i (i+1)).baseChange ℂ)
      ((filtered.gradedHodge m i).step p) ((filtered.gradedHodge m (i+1)).step p)
  graded_pure_cohomology : ∀ m n : ℤ, IsPure (m+n)
    ((filtered.weightGradedHodgeFiltered m).cohomologyHodge n)

namespace NormalizedRationalMixedHodgeComplex

instance gradedCohomology_finiteDimensional
    (H : NormalizedRationalMixedHodgeComplex.{u}) (m n : ℤ) :
    FiniteDimensional ℚ ((H.filtered.weightGraded m).homology n) :=
  H.graded_finite_cohomology m n

instance cohomology_finiteDimensional
    (H : NormalizedRationalMixedHodgeComplex.{u}) (n : ℤ) :
    FiniteDimensional ℚ (H.filtered.complex.homology n) :=
  H.finite_cohomology n

def weightGradedHodgeComplex (H : NormalizedRationalMixedHodgeComplex.{u}) (m : ℤ) :
    RationalHodgeComplex.{u} m where
  filtered := H.filtered.weightGradedHodgeFiltered m
  isHodgeComplex := {
    bounded_below := by
      obtain ⟨N,hN⟩ := H.bounded_below
      exact ⟨N,H.filtered.weightGraded_isStrictlyGE m N hN⟩
    finite_cohomology := H.graded_finite_cohomology m
    strict_differential := H.graded_strict_differential m
    pure_cohomology := H.graded_pure_cohomology m }

def gradedCohomologyPure (H : NormalizedRationalMixedHodgeComplex.{u}) (m n : ℤ) :
    PureHodgeStructure ((H.filtered.weightGraded m).homology n) (m+n) :=
  (H.weightGradedHodgeComplex m).cohomologyPure n

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge
