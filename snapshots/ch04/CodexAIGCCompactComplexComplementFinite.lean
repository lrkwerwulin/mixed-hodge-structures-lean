import CodexAIGCCh04LogarithmicComplementComparison
import CodexAIGCCompactComplexResidueFinite
import CodexAIGCFilteredHypercohomologyFinite

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory

namespace CodexAIGC.CompactComplexComplementFinite

open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} [CompactSpace X.space] (D : SimpleNormalCrossingDivisor X)

/-- Finiteness of logarithmic hypercohomology follows from the original
weight filtration and its actual residue quotients. -/
theorem logarithmic (k : ℤ) :
    Module.Finite ℂ (hypercohomology ℂ X.space (logarithmicPlus D) k) := by
  let C := (logBifiltered D).weightFrontend
  letI : C.complex.IsStrictlyGE 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyGE
      ((logarithmicDeRhamNat D).extend ComplexShape.embeddingUpNat) 0)
  exact FilteredHypercohomologyFinite.of_graded C 0
    (CompactComplexResidueFinite.gradeFinite D) k

/-- The ordinary cohomology of the complement has finite dimension over
the complex numbers, for the actual SNC divisor on a compact manifold. -/
theorem ordinary (k : ℤ) :
    Module.Finite ℂ (ordinaryCohomology ℂ (TopCat.of D.openComplement) k) := by
  letI := logarithmic D k
  exact Module.Finite.equiv (CompactComplexResidueFinite.logarithmicComplementIso D k).toLinearEquiv

end CodexAIGC.CompactComplexComplementFinite

#print axioms CodexAIGC.CompactComplexComplementFinite.logarithmic
#print axioms CodexAIGC.CompactComplexComplementFinite.ordinary
