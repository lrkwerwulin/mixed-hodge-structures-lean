import CodexAIGCFilteredCohomologySplitting
import CodexAIGCBoundedCochainComparisons
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge
open CategoryTheory

/-- A native single-F bounded-below complex. Its terms need not be finite
 dimensional. The auxiliary W=0 realization is only an implementation bridge. -/
structure NativeFilteredCochain (K : Type v) [Field K] where
  complex : CochainComplex (ModuleCat.{u} K) ℤ
  boundedBelow : ∃ N : ℤ, complex.IsStrictlyGE N
  filtration : ∀ i, DecreasingFiltration K (complex.X i)
  filtration_preserves : ∀ i j p,
    ((filtration i).step p).map (complex.d i j).hom ≤ (filtration j).step p

namespace NativeFilteredCochain
variable {K : Type v} [Field K] (C : NativeFilteredCochain.{u} K)

def toBounded : Comparison.BoundedCochain (ModuleCat.{u} K) where
  complex := C.complex
  boundedBelow := C.boundedBelow

def toBifiltered : BifilteredCochainComplex.{u} K where
  complex := C.complex
  weight _ := IncreasingFiltration.concentrated 0
  weight_preserves := by
    intro i j a
    by_cases ha : a<0 <;> simp [IncreasingFiltration.concentrated,ha]
  filtration := C.filtration
  filtration_preserves := C.filtration_preserves

def DifferentialStrict : Prop := C.toBifiltered.DifferentialStrict

/-- The actual induced filtration, obtained by restricting F to the genuine
 cycles and then mapping along the actual cohomology projection. -/
def cohomologyFiltration (n : ℤ) : DecreasingFiltration K (C.complex.homology n) :=
  C.toBifiltered.cohomologyFiltration n

@[simp] theorem toBifiltered_complex : C.toBifiltered.complex=C.complex := rfl
@[simp] theorem toBifiltered_filtration (n : ℤ) : C.toBifiltered.filtration n=C.filtration n := rfl
end NativeFilteredCochain
end CodexAIGC.MixedHodge