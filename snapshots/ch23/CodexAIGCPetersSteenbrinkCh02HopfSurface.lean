import CodexAIGCPetersSteenbrinkCh02StrongHodge

/-! Example 2.26, with the Hodge filtration and its two grades corrected
for the standard compact Hopf surface. -/

noncomputable section

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits Topology Ch04
attribute [local instance] Classical.propDecidable

private abbrev HopfCover := {z : Fin 2 → ℂ // z ≠ 0}

private def hopfCoordinates {X : AnalyticManifold} (p : C(HopfCover, X.space))
    (e : Chart X) (z : Fin 2 → ℂ) : Coordinates X :=
  if hz : z ≠ 0 then e.val (p ⟨z,hz⟩) else 0

/-- The analytic quotient by the actual dilations 2^m, with a local
holomorphic coordinate comparison from the punctured complex plane of dimension two. -/
structure StandardHopfSurface where
  manifold : AnalyticManifold
  dimension : manifold.dimension = 2
  compact : CompactSpace manifold.space
  projection : C(HopfCover, manifold.space)
  quotient : IsQuotientMap projection
  fibers : ∀ x y : HopfCover, projection x = projection y ↔
    ∃ m : ℤ, y.val = (2 : ℂ)^m • x.val
  localCoordinates : ∀ (e : Chart manifold) (z : HopfCover), projection z ∈ e.val.source →
    AnalyticAt ℂ (hopfCoordinates projection e) z.val ∧
      Function.Bijective (fderiv ℂ (hopfCoordinates projection e) z.val)

theorem exists_standardHopfSurface : Nonempty StandardHopfSurface := by
  sorry

/-- Degeneration for compact complex surfaces in Example 2.26. -/
theorem example_2_26_surfaceDegeneration (X : AnalyticManifold) [CompactSpace X.space]
    (_ : X.dimension = 2) : DeRhamDegeneratesAtEOne X := by
  sorry

/-- The standard Hopf surface has b₁=1. The first filtration step
vanishes, as do both putative Hodge subspaces, although E₁ degenerates. -/
theorem example_2_26_hopf (H : StandardHopfSurface) :
    let X := H.manifold
    let C := hypercohomology ℂ X.space (holomorphicDeRhamPlus X) 1
    let F := putativeHodgeFiltration X 1
    DeRhamDegeneratesAtEOne X ∧
      Module.finrank ℂ C = 1 ∧
      IsZero (DolbeaultCohomology X 1 0) ∧ Module.finrank ℂ (DolbeaultCohomology X 0 1) = 1 ∧
      F.step 1 = ⊥ ∧ F.step 0 = ⊤ ∧
      (∀ p : Fin 2, componentInTotalDegree X 1 p = ⊥) ∧
      ¬ IsRealPure 1 (bettiPutativeHodgeFiltration X 1 (canonicalRealDeRhamComparison X 1)) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
