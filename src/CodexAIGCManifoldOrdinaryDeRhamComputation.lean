import CodexAIGCManifoldFormSmoothModuleRealization
import CodexAIGCManifoldDeRhamGlobalSectionsIso
import CodexAIGCNativeAcyclicHypercohomologyComputation
import CodexAIGCNativeCycleGlobalSectionsAcyclic
import CodexAIGCNativeComplexFunctorExtendIso

/-! Ordinary global de Rham cohomology computes the actual derived global
sections of the native constant real sheaf. Its form-term acyclicity is
derived from the actual smooth-module Godement calculation. No integration,
singular-cohomology or harmonic representative statement is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
open NativeModuleSheaves
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem nativeManifoldDeRhamTerm_globalSectionsAcyclic (i : ℤ) :
    NativeGlobalSectionsAcyclic ℝ (TopCat.of M)
      ((nativeManifoldDeRhamBoundedComplex (M := M) I).obj.X i) := by
  let K := manifoldDeRhamSheafComplex (M := M) I
  by_cases hi : 0 ≤ i
  · have he : ComplexShape.embeddingUpNat.f (Int.toNat i) = i := by
      simpa using Int.toNat_of_nonneg hi
    apply nativeGlobalSectionsAcyclic_of_iso ℝ (TopCat.of M)
      (K.extendXIso ComplexShape.embeddingUpNat he).symm
    exact manifoldDifferentialFormSheaf_globalSectionsAcyclic I (Int.toNat i)
  · apply nativeGlobalSectionsAcyclic_of_isZero
    exact K.isZero_extend_X ComplexShape.embeddingUpNat i (by
      intro j hj
      change (j : ℤ) = i at hj
      omega)

def nativeManifoldDeRhamHypercohomologyGlobalIso (n : ℕ) :
    (nativeHypercohomologyFunctor ℝ (TopCat.of M) (n : ℤ)).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf ℝ (TopCat.of M))).Q.obj
        (nativeManifoldDeRhamBoundedComplex (M := M) I)) ≅
    (manifoldDeRhamComplex (M := M) I).homology n :=
  nativeAcyclicHypercohomologyComputedIso ℝ (TopCat.of M)
    (nativeManifoldDeRhamBoundedComplex (M := M) I)
    (nativeManifoldDeRhamTerm_globalSectionsAcyclic I) (n : ℤ) ≪≫
  (homologyFunctor (ModuleCat.{0} ℝ) (.up ℤ) (n : ℤ)).mapIso
    (nativeFunctorMapComplexExtendIso (nativeGlobalSections ℝ (TopCat.of M))
      (manifoldDeRhamSheafComplex (M := M) I) ComplexShape.embeddingUpNat) ≪≫
  (((nativeGlobalSections ℝ (TopCat.of M)).mapHomologicalComplex (.up ℕ)).obj
    (manifoldDeRhamSheafComplex (M := M) I)).extendHomologyIso
      ComplexShape.embeddingUpNat
        (show ComplexShape.embeddingUpNat.f n = (n : ℤ) from rfl) ≪≫
  (homologyFunctor (ModuleCat.{0} ℝ) (.up ℕ) n).mapIso
    (manifoldDeRhamGlobalSectionsComplexIso I)

def manifoldOrdinaryDeRhamCohomologyIso (n : ℕ) :
    (manifoldDeRhamComplex (M := M) I).homology n ≅
      (nativeDerivedGlobalSections ℝ (TopCat.of M) n).obj
        (nativeManifoldConstantRealSheaf (M := M)) :=
  (nativeManifoldDeRhamHypercohomologyGlobalIso I n).symm ≪≫
    nativeManifoldDeRhamHypercohomologyIso (M := M) I n

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
