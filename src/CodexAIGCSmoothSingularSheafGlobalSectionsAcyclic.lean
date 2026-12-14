import CodexAIGCNativeFlasqueGodementAcyclic
import CodexAIGCSmoothSingularSheafFlasque
import CodexAIGCSmoothSingularSheafDerivedComparison
import CodexAIGCNativeCycleGlobalSectionsAcyclic

/-! Actual global-sections acyclicity of smooth singular sheaf terms,
derived from their proved flasqueness and the genuine Godement computation.
The bounded integer extension includes genuine zero terms below zero. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeModuleSheaves
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  [T2Space M] [SigmaCompactSpace M]

theorem smoothSingularSheafTerm_globalSectionsAcyclic (n : ℕ) :
    NativeGlobalSectionsAcyclic ℝ (TopCat.of M)
      ((smoothSingularSheafComplex (M := M) I).X n) := by
  letI : TopCat.Sheaf.IsFlasque ((smoothSingularSheafComplex (M := M) I).X n) :=
    manifoldSmoothSingularSheaf_isFlasque I n
  exact nativeFlasqueSheaf_globalSectionsAcyclic _

theorem nativeSmoothSingularSheafTerm_globalSectionsAcyclic (i : ℤ) :
    NativeGlobalSectionsAcyclic ℝ (TopCat.of M)
      ((nativeSmoothSingularSheafBoundedComplex (M := M) I).obj.X i) := by
  let K := smoothSingularSheafComplex (M := M) I
  by_cases hi : 0 ≤ i
  · have he : ComplexShape.embeddingUpNat.f (Int.toNat i) = i := by
      simpa using Int.toNat_of_nonneg hi
    apply nativeGlobalSectionsAcyclic_of_iso ℝ (TopCat.of M)
      (K.extendXIso ComplexShape.embeddingUpNat he).symm
    exact smoothSingularSheafTerm_globalSectionsAcyclic I (Int.toNat i)
  · apply nativeGlobalSectionsAcyclic_of_isZero
    exact K.isZero_extend_X ComplexShape.embeddingUpNat i (by
      intro j hj
      change (j : ℤ) = i at hj
      omega)

end CodexAIGC.MixedHodge.SmoothSingular
