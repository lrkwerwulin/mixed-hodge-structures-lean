import CodexAIGCPetersSteenbrinkCh02StrongHodge
import CodexAIGCPetersSteenbrinkCh02KahlerHodgeStatements
import CodexAIGCPetersSteenbrinkCh02BettiPullback
import CodexAIGCPetersSteenbrinkCh02RealSubringHodgeComplex

/-! The Hodge substructure in Theorem 2.29 and the bimeromorphic clause
of Example 2.34, on the actual cohomology and comparison morphisms. -/

noncomputable section

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory Ch04

/-- Theorem 2.29. The Hodge filtration on Y transports to the filtration
induced on the image of the actual real pullback. -/
theorem theorem_2_29_pullback (X Y : AnalyticManifold) [CompactSpace X.space] [CompactSpace Y.space]
    (_ : KahlerForm X) (f : X.space ⟶ Y.space) (hs : Function.Surjective f)
    (hf : (manifoldAsVManifold X).IsHolomorphicOn (manifoldAsVManifold Y) ⊤
      (fun z : (⊤ : TopologicalSpace.Opens X.space) => f z)) (n : ℤ) :
    let g := (bettiPullback ℝ f n).hom
    let gC := g.baseChange ℂ
    let FX := bettiPutativeHodgeFiltration X n (canonicalRealDeRhamComparison X n)
    let FY := bettiPutativeHodgeFiltration Y n (canonicalRealDeRhamComparison Y n)
    Function.Injective g ∧ (∀ p : ℤ, (FY.step p).map gC = FX.step p ⊓ LinearMap.range gC) := by
  sorry

/-- Example 2.34 for a manifold bimeromorphic to a Kähler manifold,
with the original constant sheaf and actual comparison fixed. -/
theorem example_2_34_bimeromorphic (R : Subring ℝ) [IsNoetherianRing R]
    [CanonicalRationalization.HasField R]
    (X Y : AnalyticManifold) [CompactSpace X.space] (_ : KahlerForm Y)
    (h : BimeromorphicManifolds X Y) :
    ∃ H : NativeGeneralSheafHodgeComplex R X.space 0,
      H.source = constantPlus R X.space ∧ H.native = filteredHolomorphicDeRham X ∧
      HEq H.comparison (hodgeDeRhamSheafComparison R X) := by
  sorry

/-- Example 2.34 over every Noetherian real subring. The same constant
augmentation and filtered holomorphic de Rham complex are retained. -/
def kahlerRealSubringSheafHodgeComplex (R : Subring ℝ) [IsNoetherianRing R]
    (X : AnalyticManifold) [CompactSpace X.space] (ω : KahlerForm X) :
    RealSubringSheafHodgeComplex R X.space 0 where
  source := constantPlus R X.space
  native := filteredHolomorphicDeRham X
  comparison := hodgeDeRhamSheafComparison R X
  comparison_iso := by sorry
  comparison_cohomology := by sorry
  cohomology_finite := by sorry
  differential_strict := by sorry
  cohomology_pure := by sorry

theorem example_2_34_bimeromorphic_realSubring (R : Subring ℝ) [IsNoetherianRing R]
    (X Y : AnalyticManifold) [CompactSpace X.space] (_ : KahlerForm Y)
    (h : BimeromorphicManifolds X Y) :
    ∃ H : RealSubringSheafHodgeComplex R X.space 0,
      H.source = constantPlus R X.space ∧ H.native = filteredHolomorphicDeRham X ∧
      HEq H.comparison (hodgeDeRhamSheafComparison R X) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
