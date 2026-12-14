import CodexAIGCGenericHomologyComparison
import CodexAIGCFilteredCohomologySplitting
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory
variable {K : Type v} [Field K]

def filtrationAsWeight (C : BifilteredCochainComplex.{u} K) : WeightedCochainComplex.{u} K where
  complex := C.complex
  weight n := (C.filtration n).reverse
  weight_preserves i j a := C.filtration_preserves i j (-a)

def filtrationWeightedMap {C D : BifilteredCochainComplex.{u} K}
    (f : C.complex ⟶ D.complex)
    (hf : ∀ n p, ((C.filtration n).step p).map (f.f n).hom ≤ (D.filtration n).step p) :
    WeightedCochainComplex.Map C.filtrationAsWeight D.filtrationAsWeight where
  chainMap := f
  weight_preserves n a := hf n (-a)

theorem actualHomologyMap_preserves {C D : BifilteredCochainComplex.{u} K}
    (f : C.complex ⟶ D.complex)
    (hf : ∀ n p, ((C.filtration n).step p).map (f.f n).hom ≤ (D.filtration n).step p)
    (n p : ℤ) :
    ((C.cohomologyFiltration n).step p).map (HomologicalComplex.homologyMap f n).hom ≤
      (D.cohomologyFiltration n).step p := by
  let fw := filtrationWeightedMap f hf
  have hh := fw.cohomologyLinear_preserves_weight n (-p)
  rw [fw.cohomologyLinear_eq_homologyMap n] at hh
  simpa only [WeightedCochainComplex.cohomologyWeight,filtrationAsWeight,
    IncreasingFiltration.restrict,IncreasingFiltration.map,DecreasingFiltration.reverse,
    cohomologyFiltration,cycleFiltration,DecreasingFiltration.restrict,DecreasingFiltration.map,
    neg_neg] using! hh
end CodexAIGC.MixedHodge.BifilteredCochainComplex
