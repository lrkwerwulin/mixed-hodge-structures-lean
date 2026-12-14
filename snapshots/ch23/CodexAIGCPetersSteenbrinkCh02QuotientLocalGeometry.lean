import CodexAIGCPetersSteenbrinkCh02NormalCanonicalSheaf
import CodexAIGCPetersSteenbrinkCh02QuotientDuality
import CodexAIGCPetersSteenbrinkCh02OrientedThom

/-! The local unitary presentation and the rational homology
condition preceding Example 2.44. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology ContinuousSingular

private def hermitianSquaredNorm {n : ℕ} (z : QuotientCoordinates n) : ℝ :=
  ∑ i : Fin n, Complex.normSq (z i)

/-- A centered unitary ball quotient. The representation extends
the actual action of the chart, and is faithful. -/
structure UnitaryQuotientChart (X : VManifold) (x : X.space) where
  chart : FiniteHolomorphicQuotientChart X.space X.dimension
  compatible : ∀ (U : Opens X.space), U ≤ chart.image → ∀ u : U → ℂ,
    chart.IsHolomorphic U u ↔ X.IsHolomorphic U u
  radius : ℝ
  radius_pos : 0 < radius
  domain_eq : (chart.domain : Set (QuotientCoordinates X.dimension)) =
    {z | hermitianSquaredNorm z < radius ^ 2}
  origin_mem : (0 : QuotientCoordinates X.dimension) ∈ chart.domain
  center : ((chart.projection ⟨0, origin_mem⟩ : chart.image) : X.space) = x
  linearAction : letI := chart.groupStructure
    chart.group →* (QuotientCoordinates X.dimension ≃ₗ[ℂ] QuotientCoordinates X.dimension)
  faithful : Function.Injective linearAction
  unitary : ∀ g : chart.group, ∀ z : QuotientCoordinates X.dimension,
    hermitianSquaredNorm (linearAction g z) = hermitianSquaredNorm z
  restricts : ∀ g : chart.group, ∀ z : chart.domain, (chart.action g z).val = linearAction g z.val

theorem exists_unitaryQuotientChart (X : VManifold) (x : X.space) :
    Nonempty (UnitaryQuotientChart X x) := by
  sorry

def UnitaryQuotientChart.reflections {X : VManifold} {x : X.space}
    (C : UnitaryQuotientChart X x) : Set C.chart.group :=
  {g | Module.finrank ℂ ((QuotientCoordinates X.dimension) ⧸
    LinearMap.ker ((C.linearAction g).toLinearMap - LinearMap.id)) = 1}

theorem unitaryQuotient_regular_iff {X : VManifold} {x : X.space} (C : UnitaryQuotientChart X x) :
    letI := C.chart.groupStructure
    IsRegularLocalRing (X.asComplexRingedSpace.holomorphicStalk x) ↔ Subgroup.closure C.reflections = ⊤ := by
  sorry

theorem unitaryQuotient_reflectionSubgroup_normal {X : VManifold} {x : X.space}
    (C : UnitaryQuotientChart X x) :
    letI := C.chart.groupStructure
    (Subgroup.closure C.reflections).Normal := by
  sorry

private def puncturedOpen (X : VManifold) (x : X.space) : Opens X.space := by
  letI := X.hausdorff
  exact ⟨{x}ᶜ, isClosed_singleton.isOpen_compl⟩

/-- Genuine local relative rational singular homology of the pair
`(X, X \ {x})`. -/
abbrev localRationalHomology (X : VManifold) (x : X.space) (n : ℕ) :=
  (cokernel ((continuousChainFunctor ℚ).map (Opens.inclusion' (puncturedOpen X x)))).homology n

theorem rationalHomologyManifold (X : VManifold) (x : X.space) :
    Nonempty (localRationalHomology X x (2*X.dimension) ≃ₗ[ℚ] ℚ) ∧
    ∀ n : ℕ, n ≠ 2*X.dimension → IsZero (localRationalHomology X x n) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
