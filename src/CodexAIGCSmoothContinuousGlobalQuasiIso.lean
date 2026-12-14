import CodexAIGCSmoothSingularSheafGlobalSectionsAcyclic
import CodexAIGCContinuousSingularSheafGlobalSectionsAcyclic
import CodexAIGCSmoothContinuousSheafComparisonQuasiIso
import CodexAIGCSmoothContinuousGlobalUnitSquare
import CodexAIGCManifoldOrdinaryDeRhamComputation
import CodexAIGCNativeComplexFunctorExtendNaturality

/-! The actual raw restriction from continuous to smooth real singular
cochains is a quasi-isomorphism on finite-dimensional Hausdorff sigma-compact
boundaryless manifolds. Both term Gamma acyclicity and the actual canonical
raw/global square are proved; no smoothing quasi-isomorphism is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeModuleSheaves ManifoldDifferentialForms ContinuousSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

local instance : (nativeGlobalSections ℝ (TopCat.of M)).PreservesZeroMorphisms := by
  dsimp only [nativeGlobalSections]
  letI : (Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M))
      (ModuleCat.{0} ℝ)).Additive := Functor.additive_of_preserves_binary_products _
  infer_instance

lemma smoothContinuousGlobalSectionsComparison_quasiIso :
    QuasiIso (((nativeGlobalSections ℝ (TopCat.of M)).mapHomologicalComplex (.up ℕ)).map
      (smoothContinuousSheafComparison (M := M) I)) := by
  letI : MetrizableSpace M := Manifold.metrizableSpace I M
  let Γ := nativeGlobalSections ℝ (TopCat.of M)
  letI : Γ.PreservesZeroMorphisms := by
    change (nativeGlobalSections ℝ (TopCat.of M)).PreservesZeroMorphisms
    infer_instance
  let K := continuousCochainSheafComplex ℝ M
  let L := smoothSingularSheafComplex (M := M) I
  let a := smoothContinuousSheafComparison (M := M) I
  letI : QuasiIso a := smoothContinuousSheafComparison_quasiIso (M := M) I
  let f : nativeContinuousSingularSheafBoundedComplex (M := M) ⟶
      nativeSmoothSingularSheafBoundedComplex (M := M) I :=
    ObjectProperty.homMk (extendMap a ComplexShape.embeddingUpNat)
  letI : QuasiIso f.hom := by
    change QuasiIso (extendMap (smoothContinuousSheafComparison (M := M) I)
      ComplexShape.embeddingUpNat)
    infer_instance
  letI : QuasiIso ((Γ.mapHomologicalComplex (.up ℤ)).map f.hom) :=
    nativeGlobalSections_map_quasiIso_of_acyclic_terms ℝ (TopCat.of M) f
      (nativeContinuousSingularSheafTerm_globalSectionsAcyclic (M := M))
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

lemma smoothSingularCochainRestriction_global_quasiIso :
    QuasiIso (smoothSingularCochainRestriction (M := M) I) := by
  letI : MetrizableSpace M := Manifold.metrizableSpace I M
  letI := TopologicalSpace.metrizableSpaceMetric M
  letI : ParacompactSpace M := inferInstance
  letI : NormalSpace M := inferInstance
  letI := smoothContinuousGlobalSectionsComparison_quasiIso (M := M) I
  haveI : QuasiIso (smoothSingularCochainRestriction (M := M) I ≫
      nativeSmoothSingularGlobalSheafificationUnit (M := M) I) := by
    rw [smoothContinuous_nativeGamma_square]
    infer_instance
  exact quasiIso_of_comp_right (smoothSingularCochainRestriction (M := M) I)
    (nativeSmoothSingularGlobalSheafificationUnit (M := M) I)

def smoothContinuousCohomologyIso (n : ℕ) :
    (continuousSingularCochainComplex (M := M)).homology n ≅
      (smoothSingularCochainComplex (M := M) I).homology n := by
  letI := smoothSingularCochainRestriction_global_quasiIso (M := M) I
  exact asIso (HomologicalComplex.homologyMap
    (smoothSingularCochainRestriction (M := M) I) n)

lemma smoothContinuousCohomologyIso_hom (n : ℕ) :
    (smoothContinuousCohomologyIso (M := M) I n).hom =
      HomologicalComplex.homologyMap (smoothSingularCochainRestriction (M := M) I) n := rfl

end CodexAIGC.MixedHodge.SmoothSingular
