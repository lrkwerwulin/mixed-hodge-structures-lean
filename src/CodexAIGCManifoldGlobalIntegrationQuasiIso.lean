import CodexAIGCSmoothSingularSheafGlobalSectionsAcyclic
import CodexAIGCManifoldGlobalIntegrationUnitSquare
import CodexAIGCManifoldOrdinaryDeRhamComputation
import CodexAIGCNativeComplexFunctorExtendNaturality

/-! Actual ordinary-global integration quasi-isomorphism on genuine
finite-dimensional Hausdorff sigma-compact smooth manifolds. Its sheaf
quasi-isomorphism is mapped through proved acyclic terms; the canonical
raw-global square and actual sheafification comparison give the result. -/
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

lemma nativeManifoldIntegrationGlobalSections_quasiIso :
    QuasiIso (((nativeGlobalSections ℝ (TopCat.of M)).mapHomologicalComplex (.up ℕ)).map
      (nativeManifoldIntegrationSheafMap (M := M) I)) := by
  let Γ := nativeGlobalSections ℝ (TopCat.of M)
  letI : Γ.PreservesZeroMorphisms := by
    change (nativeGlobalSections ℝ (TopCat.of M)).PreservesZeroMorphisms
    infer_instance
  let K := manifoldDeRhamSheafComplex (M := M) I
  let L := smoothSingularSheafComplex (M := M) I
  let a := nativeManifoldIntegrationSheafMap (M := M) I
  let f : nativeManifoldDeRhamBoundedComplex (M := M) I ⟶
      nativeSmoothSingularSheafBoundedComplex (M := M) I :=
    ObjectProperty.homMk (extendMap a ComplexShape.embeddingUpNat)
  letI : QuasiIso f.hom := by
    change QuasiIso (extendMap (nativeManifoldIntegrationSheafMap (M := M) I)
      ComplexShape.embeddingUpNat)
    infer_instance
  letI : QuasiIso ((Γ.mapHomologicalComplex (.up ℤ)).map f.hom) :=
    nativeGlobalSections_map_quasiIso_of_acyclic_terms ℝ (TopCat.of M) f
      (nativeManifoldDeRhamTerm_globalSectionsAcyclic I)
      (nativeSmoothSingularSheafTerm_globalSectionsAcyclic I)
  let g := (Γ.mapHomologicalComplex (.up ℕ)).map a
  have hs := nativeFunctorMapComplexExtendIso_naturality Γ ComplexShape.embeddingUpNat a
  have hcomp : QuasiIso
      ((nativeFunctorMapComplexExtendIso Γ K ComplexShape.embeddingUpNat).hom ≫
        extendMap g ComplexShape.embeddingUpNat) := by
    rw [←hs]
    change QuasiIso ((Γ.mapHomologicalComplex (.up ℤ)).map f.hom ≫ _)
    infer_instance
  letI := hcomp
  letI : QuasiIso (extendMap g ComplexShape.embeddingUpNat) :=
    quasiIso_of_comp_left
      (nativeFunctorMapComplexExtendIso Γ K ComplexShape.embeddingUpNat).hom _
  exact (quasiIso_extendMap_iff g ComplexShape.embeddingUpNat).mp inferInstance

lemma integrationCochainMap_global_quasiIso :
    QuasiIso (integrationCochainMap (M := M) I) := by
  letI : MetrizableSpace M := Manifold.metrizableSpace I M
  letI := TopologicalSpace.metrizableSpaceMetric M
  letI : ParacompactSpace M := inferInstance
  letI : NormalSpace M := inferInstance
  letI := nativeManifoldIntegrationGlobalSections_quasiIso (M := M) I
  haveI : QuasiIso (integrationCochainMap (M := M) I ≫
      nativeSmoothSingularGlobalSheafificationUnit (M := M) I) := by
    rw [integrationCochainMap_nativeGamma_square]
    infer_instance
  exact quasiIso_of_comp_right (integrationCochainMap (M := M) I)
    (nativeSmoothSingularGlobalSheafificationUnit (M := M) I)

end CodexAIGC.MixedHodge.SmoothSingular
