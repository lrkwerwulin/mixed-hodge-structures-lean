import CodexAIGCNativeGeneralSheafHodgeComplex

/-! The defining pure induced filtration gives an actual Hodge structure
on ORIGINAL R-hypercohomology, retaining its torsion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeGeneralSheafHodgeComplex
open CategoryTheory NativeSheafCoefficients
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
    {X : TopCat} {m : ℤ} (H : NativeGeneralSheafHodgeComplex R X m)

instance cohomologyFinite (n : ℤ) :
    Module.Finite R ((hypercohomologyComparisonFunctor X R n).obj H.source) :=
  H.cohomology_finite n

def cohomologyHodgeStructure (n : ℤ) :
    CoefficientHodgeStructure R ((hypercohomologyComparisonFunctor X R n).obj H.source) where
  realHodge := RealHodgeStructure.ofPure {
    hodge := NativeGeneralSheafHodgeComplexData.realInducedFiltration
      H.comparison H.comparison_induced_structure n
    opposed := H.cohomology_pure n }

lemma cohomologyHodgeStructure_isWeight (n : ℤ) :
    (H.cohomologyHodgeStructure n).IsWeight (m+n) :=
  RealHodgeStructure.ofPure_isWeight _

lemma cohomologyHodgeStructure_real_hodge_step (n p : ℤ) :
    (H.cohomologyHodgeStructure n).realHodge.hodge.step p =
    (NativeGeneralSheafHodgeComplexData.realInducedFiltration
      H.comparison H.comparison_induced_structure n).step p :=
  RealHodgeStructure.ofPure_hodge_step _ p

end CodexAIGC.MixedHodge.NativeGeneralSheafHodgeComplex