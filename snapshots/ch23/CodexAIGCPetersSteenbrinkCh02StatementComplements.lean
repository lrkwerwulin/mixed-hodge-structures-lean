import CodexAIGCPetersSteenbrinkCh02StrongFunctoriality
import CodexAIGCPetersSteenbrinkCh02HopfSurface
import CodexAIGCPetersSteenbrinkCh02AlgebraicDegeneration

/-! The remaining assertion clauses in 2.23, 2.26 and 2.30.
These declarations specify the actual geometric inputs and cohomology maps.
Only their proofs are deferred. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
open CategoryTheory Ch04 AlgebraicGeometry TopologicalSpace

/-- The last sentence of 2.30 extends BOTH conclusions of 2.29 to
a source bimeromorphic to a Kähler manifold. In particular the map is
the actual pullback and its image has the induced Hodge filtration. -/
theorem corollary_2_30_pullback
    (X Y Z : AnalyticManifold) [CompactSpace X.space] [CompactSpace Y.space]
    (ω : KahlerForm Z) (hXZ : BimeromorphicManifolds X Z)
    (f : X.space ⟶ Y.space) (hs : Function.Surjective f)
    (hf : (manifoldAsVManifold X).IsHolomorphicOn (manifoldAsVManifold Y) ⊤
      (fun z : (⊤ : TopologicalSpace.Opens X.space) => f z)) (n : ℕ) :
    HasStrongHodgeDecomposition Y n ∧
      let g := (bettiPullback ℝ f (n : ℤ)).hom
      let gC := g.baseChange ℂ
      let FX := bettiPutativeHodgeFiltration X n (canonicalRealDeRhamComparison X n)
      let FY := bettiPutativeHodgeFiltration Y n (canonicalRealDeRhamComparison Y n)
      Function.Injective g ∧
        ∀ p : ℤ, (FY.step p).map gC = FX.step p ⊓ LinearMap.range gC := by
  sorry

/-- The compact smooth algebraic case mentioned in 2.30 does not
require projectivity of the given variety. -/
theorem corollary_2_30_compact_algebraic (U : SmoothVariety)
    [CompactSpace U.analytic.space] (n : ℕ) :
    HasStrongHodgeDecomposition U.analytic n := by
  sorry

/-- The representative clause 2.28(1), with actual pure-type forms.
Their sum represents the GIVEN de Rham class, and each summand is
closed for both components of d. -/
theorem strongHodge_closedRepresentatives (X : AnalyticManifold) (n : ℕ)
    (h : HasStrongHodgeDecomposition X n) (x : (smoothDeRham X).homology n) :
    ∃ a : ∀ p : Fin (n+1), smoothClosedBidegree X n p,
      (∑ p : Fin (n+1), smoothBidegreeClass X n p (a p)) = x ∧
      ∀ p : Fin (n+1), smoothDbar X n p (a p).val = 0 ∧
        smoothDprime X n p (a p).val = 0 := by
  sorry

/-- The general non-Kähler surface assertion in 2.26. Connectedness
is made explicit so disjoint unions cannot cancel parity. -/
theorem example_2_26_nonKahler_odd (X : AnalyticManifold)
    [CompactSpace X.space] [ConnectedSpace X.space]
    (hdim : X.dimension = 2) (hnk : IsEmpty (KahlerForm X)) :
    Odd (Module.finrank ℝ (ordinaryCohomology ℝ X.space 1)) := by
  sorry

/-- The existence of positive-characteristic surface counterexamples
mentioned in 2.23, on genuine smooth proper schemes. -/
structure PositiveCharacteristicSurfaceCounterexample where
  p : ℕ
  prime : p.Prime
  field : Type
  fieldStructure : Field field
  characteristic : letI := fieldStructure; CharP field p
  scheme : Scheme.{0}
  toBase : letI := fieldStructure; scheme ⟶ Spec (CommRingCat.of field)
  smooth : letI := fieldStructure; Smooth toBase
  proper : letI := fieldStructure; IsProper toBase
  dimension : topologicalKrullDim scheme = 2
  not_degenerate : letI := fieldStructure; ¬ AlgebraicDeRhamDegeneratesAtEOne toBase

theorem remark_2_23_counterexamples : Nonempty PositiveCharacteristicSurfaceCounterexample := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
