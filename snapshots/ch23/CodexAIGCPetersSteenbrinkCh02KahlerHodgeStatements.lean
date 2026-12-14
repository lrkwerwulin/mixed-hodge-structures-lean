import CodexAIGCAnalyticKahlerForm
import CodexAIGCPetersSteenbrinkCh02DeRhamBetti
import CodexAIGCPetersSteenbrinkCh02DeRhamDegeneration
import CodexAIGCNativeGeneralSheafHodgeComplex

/-! Degeneration and purity on a compact Kähler manifold, and the actual
ordinary Hodge–de Rham complex of sheaves from Example 2.34. -/

noncomputable section

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory NativeModuleSheaves NativeSheafCoefficients
open Ch04

/-- The E1-degeneration clause of Proposition 2.22. -/
theorem proposition_2_22_degenerates (X : AnalyticManifold) [CompactSpace X.space]
    (_ : KahlerForm X) : DeRhamDegeneratesAtEOne X := by
  sorry

/-- The Betti form of the pure Hodge filtration on a compact Kähler manifold. -/
theorem proposition_2_22_realPure (X : AnalyticManifold) [CompactSpace X.space]
    (_ : KahlerForm X) (k : ℤ) :
    IsRealPure (V := ordinaryCohomology ℝ X.space k) k
      (bettiPutativeHodgeFiltration X k (canonicalRealDeRhamComparison X k)) := by
  sorry

variable (R : Subring ℝ) [IsNoetherianRing R] [CanonicalRationalization.HasField R]

/-- The comparison is inclusion of constants, first changing coefficients
and then applying the holomorphic augmentation. -/
def hodgeDeRhamSheafComparison (X : AnalyticManifold) :
    SourceLinearSheafComparison X.space (algebraMap R ℂ)
      (constantPlus R X.space) (holomorphicDeRhamPlus X) :=
  .direct ⟨constantCoefficientComplex X.space (algebraMap R ℂ) ≫
    (restrictComplex X.space (algebraMap R ℂ)).map (holomorphicConstantAugmentation X)⟩

/-- Example 2.34 for compact Kähler manifolds, on the original coefficients,
with the same filtered complex used in Definition 2.21. In particular R
may be the image of the integers in the reals. -/
def hodgeDeRhamSheafHodgeComplex (X : AnalyticManifold) [CompactSpace X.space]
    (_ : KahlerForm X) : NativeGeneralSheafHodgeComplex R X.space 0 where
  source := constantPlus R X.space
  native := filteredHolomorphicDeRham X
  comparison := hodgeDeRhamSheafComparison R X
  comparison_sheaf_iso := by sorry
  comparison_induced_structure := by sorry
  cohomology_finite := by sorry
  differential_strict := by sorry
  cohomology_pure := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
