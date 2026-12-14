import CodexAIGCPetersSteenbrinkCh05Sec03RationalSingularComparison
import CodexAIGCPetersSteenbrinkCh05Sec03EuclideanMorphisms
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Chapter V: singular and sheaf Betti cohomology on certified realizations

The existing Euclidean analytification records actual affine algebraic
charts and their evaluation topology. Its existing topological properties
imply metrizability, with their recorded geometric proof obligations.
Local contractibility is a separate
geometric statement: affine complex algebraic sets are locally
contractible, and the certified chart domains form an open cover.

The rational comparison is then specialized to these spaces in every
integer degree. Its naturality holds for every continuous map, hence for
the already specified euclideanMap of an algebraic morphism. The target
is the existing sheaf Betti carrier, with no replacement cohomology object.
Finite-dimensionality transfers from that carrier along the comparison.
No mixed Hodge structure on a singular variety is selected in this module.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open CategoryTheory

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05

/-- Metrizability follows from the already stated Hausdorff, locally
compact and second-countable properties of the certified realization. -/
theorem euclidean_metrizable {X : ComplexVariety}
    (A : EuclideanAnalytification X) : TopologicalSpace.MetrizableSpace A.analytic.space := by
  obtain ⟨hT2, hcompact, hcountable⟩ := euclidean_topological_properties A
  letI : T2Space A.analytic.space := hT2
  letI : LocallyCompactSpace A.analytic.space := hcompact
  letI : SecondCountableTopology A.analytic.space := hcountable
  infer_instance

/-- Certified affine complex-algebraic charts are locally contractible.
This geometric proof is deferred. Singular points are allowed, and
nilpotents do not change the space of complex points or its topology. -/
theorem euclidean_locallyContractible {X : ComplexVariety}
    (A : EuclideanAnalytification X) : LocallyContractibleSpace A.analytic.space := by
  sorry

namespace EuclideanAnalytification

/-- The specified comparison from actual rational singular cohomology
to the existing derived constant-sheaf Betti cohomology, in every degree. -/
def singularComparisonIso {X : ComplexVariety}
    (A : EuclideanAnalytification X) (n : ℤ) :
    (singularCochains A.analytic.space).homology n ≅ Betti X A.analytic n := by
  letI := euclidean_metrizable A
  exact RationalSingularComparison.comparisonIso A.analytic.space
    (euclidean_locallyContractible A) n

/-- The actual pullback on singular cochains corresponds to the existing
constant-sheaf pullback. This applies in particular to euclideanMap A B f hf,
whose continuous map is already fixed by its algebraic complex-point map. -/
theorem singularComparisonIso_naturality {X Y : ComplexVariety}
    (A : EuclideanAnalytification X) (B : EuclideanAnalytification Y)
    (f : A.analytic.space ⟶ B.analytic.space) (n : ℤ) :
    (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (.up ℤ) n).map
        (singularCochainPullback f) ≫ (A.singularComparisonIso n).hom =
      (B.singularComparisonIso n).hom ≫ ordinaryContinuousPullback ℚ f n := by
  letI := euclidean_metrizable A
  letI := euclidean_metrizable B
  exact RationalSingularComparison.comparisonIso_naturality
    (euclidean_locallyContractible A) (euclidean_locallyContractible B) f n

/-- Finite-dimensionality of the actual AbsoluteBetti carrier follows
from the existing geometric sheaf-Betti finiteness theorem and the
specified comparison. It is not asserted for arbitrary chosen topologies. -/
theorem singularBetti_finiteDimensional {X : ComplexVariety}
    (A : EuclideanAnalytification X) (n : ℤ) :
    FiniteDimensional ℚ ((singularCochains A.analytic.space).homology n) := by
  letI := euclidean_betti_finiteDimensional A n
  exact FiniteDimensional.of_injective (A.singularComparisonIso n).hom.hom
    (A.singularComparisonIso n).toLinearEquiv.injective

end EuclideanAnalytification
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
