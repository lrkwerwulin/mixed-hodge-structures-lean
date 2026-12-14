import CodexAIGCManifoldGlobalIntegrationQuasiIso
import CodexAIGCSmoothSingularSheafDerivedComparison

/-! Actual raw smooth singular cohomology and the actual global integration
map on finite-dimensional Hausdorff sigma-compact boundaryless manifolds.
The raw sheafification unit and proved flasque-term Gamma acyclicity compute
the derived constant sheaf. No cohomology comparison is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeModuleSheaves ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

local instance : (nativeGlobalSections ℝ (TopCat.of M)).PreservesZeroMorphisms := by
  dsimp only [nativeGlobalSections]
  letI : (Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M))
      (ModuleCat.{0} ℝ)).Additive := Functor.additive_of_preserves_binary_products _
  infer_instance

def nativeSmoothSingularHypercohomologyGlobalIso (n : ℕ) :
    (nativeHypercohomologyFunctor ℝ (TopCat.of M) (n : ℤ)).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf ℝ (TopCat.of M))).Q.obj
        (nativeSmoothSingularSheafBoundedComplex (M := M) I)) ≅
    (nativeSmoothSingularSheafGlobalSectionsComplex (M := M) I).homology n :=
  nativeAcyclicHypercohomologyComputedIso ℝ (TopCat.of M)
    (nativeSmoothSingularSheafBoundedComplex (M := M) I)
    (nativeSmoothSingularSheafTerm_globalSectionsAcyclic I) (n : ℤ) ≪≫
  (homologyFunctor (ModuleCat.{0} ℝ) (.up ℤ) (n : ℤ)).mapIso
    (nativeFunctorMapComplexExtendIso (nativeGlobalSections ℝ (TopCat.of M))
      (smoothSingularSheafComplex (M := M) I) ComplexShape.embeddingUpNat) ≪≫
  (((nativeGlobalSections ℝ (TopCat.of M)).mapHomologicalComplex (.up ℕ)).obj
    (smoothSingularSheafComplex (M := M) I)).extendHomologyIso
      ComplexShape.embeddingUpNat
        (show ComplexShape.embeddingUpNat.f n = (n : ℤ) from rfl)

def smoothSingularCohomologyDerivedGlobalSectionsIso (n : ℕ) :
    (smoothSingularCochainComplex (M := M) I).homology n ≅
      (nativeDerivedGlobalSections ℝ (TopCat.of M) n).obj
        (nativeManifoldConstantRealSheaf (M := M)) := by
  letI : MetrizableSpace M := Manifold.metrizableSpace I M
  letI := TopologicalSpace.metrizableSpaceMetric M
  letI : ParacompactSpace M := inferInstance
  letI : NormalSpace M := inferInstance
  exact asIso (HomologicalComplex.homologyMap
      (nativeSmoothSingularGlobalSheafificationUnit (M := M) I) n) ≪≫
    (nativeSmoothSingularHypercohomologyGlobalIso I n).symm ≪≫
    nativeSmoothSingularSheafHypercohomologyIso (M := M) I n

def integrationCohomologyIso (n : ℕ) :
    (manifoldDeRhamComplex (M := M) I).homology n ≅
      (smoothSingularCochainComplex (M := M) I).homology n := by
  letI := integrationCochainMap_global_quasiIso (M := M) I
  exact asIso (HomologicalComplex.homologyMap (integrationCochainMap (M := M) I) n)

lemma integrationCohomologyIso_hom (n : ℕ) :
    (integrationCohomologyIso (M := M) I n).hom =
      HomologicalComplex.homologyMap (integrationCochainMap (M := M) I) n := rfl

end CodexAIGC.MixedHodge.SmoothSingular
