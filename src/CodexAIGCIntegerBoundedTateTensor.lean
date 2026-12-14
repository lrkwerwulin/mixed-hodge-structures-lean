import CodexAIGCIntegerTateTensorCohomology
import CodexAIGCBoundedCochainComparisons
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! Prepared, unverified: bounded literal original-coefficient Tate tensor
complexes. Boundedness and finite cohomology are derived from true chain isomorphisms. -/
noncomputable section
namespace CodexAIGC.MixedHodge.IntegerTateTensor
open CategoryTheory Comparison
variable (R : Type) [CommRing R] (k : ℤ)

def bounded (C : BoundedCochain (ModuleCat R)) : BoundedCochain (ModuleCat R) where
  complex := complex R k C.complex
  boundedBelow := by
    obtain ⟨N,hN⟩ := C.boundedBelow
    letI := hN
    refine ⟨N,?_⟩
    apply (complex R k C.complex).isStrictlyGE_iff N |>.mpr
    intro i hi
    letI : Subsingleton (C.complex.X i) :=
      ModuleCat.subsingleton_of_isZero (C.complex.isZero_of_isStrictlyGE N i hi)
    apply ModuleCat.isZero_iff_subsingleton.mpr
    exact Function.Injective.subsingleton (basisEquiv R k (C.complex.X i)).injective

def boundedBasisIso (C : BoundedCochain (ModuleCat R)) : bounded R k C ≅ C where
  hom := (basisChainIso R k C.complex).hom
  inv := (basisChainIso R k C.complex).inv
  hom_inv_id := (basisChainIso R k C.complex).hom_inv_id
  inv_hom_id := (basisChainIso R k C.complex).inv_hom_id

def boundedFunctor : BoundedCochain (ModuleCat R) ⥤ BoundedCochain (ModuleCat R) where
  obj C := bounded R k C
  map f := ((moduleFunctor R k).mapHomologicalComplex (ComplexShape.up ℤ)).map f
  map_id _ := CategoryTheory.Functor.map_id _ _
  map_comp _ _ := CategoryTheory.Functor.map_comp _ _ _

theorem bounded_cohomology_finite (C : BoundedCochain (ModuleCat R)) (n : ℤ)
    [Module.Finite R (C.complex.homology n)] :
    Module.Finite R ((bounded R k C).complex.homology n) :=
  Module.Finite.equiv (cohomologyBasisIso R k C.complex n).toLinearEquiv.symm

end CodexAIGC.MixedHodge.IntegerTateTensor