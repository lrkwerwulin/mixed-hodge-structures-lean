import CodexAIGCPetersSteenbrinkCh02OrientedThom
import CodexAIGCPetersSteenbrinkCh02SupportMaps
import CodexAIGCContinuousCochainSheafModel
import CodexAIGCNativeComplexFunctorExtendIso

/-! The integral supported Betti comparison for 2.38. Its chain map
is the unique lift of the actual sheafification and Godement units. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HomologicalComplex
open Ch04 NativeModuleSheaves NativeSheafCoefficients ContinuousSingular NativeSingularCochains

variable {X : AnalyticManifold} (Z : ClosedAnalyticSupport X)

private def singularSheafModel : CochainComplex.Plus (ModuleSheaf ℤ X.space) :=
  ⟨(continuousCochainSheafComplex ℤ X.space).extend ComplexShape.embeddingUpNat, ⟨0, inferInstance⟩⟩

private def singularSheafAugmentation : constantPlus ℤ X.space ⟶ singularSheafModel (X := X) :=
  ObjectProperty.homMk
    ((extendSingleIso ComplexShape.embeddingUpNat (constantSheaf ℤ X.space) 0 0 rfl).inv ≫
      extendMap (continuousConstantSheafAugmentation ℤ X.space) ComplexShape.embeddingUpNat)

local instance (T : TopCat) : (wholeSections T ℤ).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_iso (globalSectionsWholeIso T ℤ)

private def integralSingularSectionsUnitNat (T : TopCat) :
    (continuousCochainFunctor ℤ).obj (op T) ⟶
      ((wholeSections T ℤ).mapHomologicalComplex (.up ℕ)).obj (continuousCochainSheafComplex ℤ T) := by
  let P := continuousCochainPresheafComplex ℤ T
  let E := (evaluation (Opens T)ᵒᵖ (ModuleCat ℤ)).obj (op ⊤)
  let a := (NatTrans.mapHomologicalComplex
    (sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat ℤ)).unit
    (.up ℕ)).app P
  exact (continuousCochainFunctor ℤ).map (Opens.inclusion' (⊤ : Opens T)).op ≫
    (E.mapHomologicalComplex (.up ℕ)).map a

private abbrev relativeIntegralCochains :=
  (dualChainCochainComplex (relativeSupportChains Z)).extend ComplexShape.embeddingUpNat

private def relativeIntegralToGlobalGodement : relativeIntegralCochains Z ⟶
    ((nativeGodementSectionsBoundedFunctor ℤ X.space).obj (singularSheafModel (X := X))).complex := by
  let S := wholeSections X.space ℤ
  let Γ := nativeGlobalSections ℤ X.space
  let K := singularSheafModel (X := X)
  let f := dualChainMap (cokernel.π ((continuousChainFunctor ℤ).map (complementInclusion Z)))
  let Q := continuousCochainSheafComplex ℤ X.space
  exact extendMap (f ≫ integralSingularSectionsUnitNat X.space) ComplexShape.embeddingUpNat ≫
    (nativeFunctorMapComplexExtendIso S Q ComplexShape.embeddingUpNat).inv ≫
    ((NatIso.mapHomologicalComplex (globalSectionsWholeIso X.space ℤ) (.up ℤ)).app K.obj).inv ≫
    (Γ.mapHomologicalComplex (.up ℤ)).map ((nativeBoundedGodementTotalAugmentation ℤ X.space).app K).hom

private theorem exists_relativeIntegralUnitOfSupports :
    ∃! u : relativeIntegralCochains Z ⟶
        (supportedGodementComplex ℤ X.space Z.complement).obj (singularSheafModel (X := X)),
      u ≫ supportedToGlobalGodement ℤ X.space Z.complement (singularSheafModel (X := X)) =
        relativeIntegralToGlobalGodement Z := by
  sorry

private def relativeIntegralUnitOfSupports :=
  Classical.choose (exists_relativeIntegralUnitOfSupports Z)

private theorem relativeIntegralUnit_quasiIso : QuasiIso (relativeIntegralUnitOfSupports Z) := by
  sorry

private theorem singularAugment_supports_isIso (n : ℤ) :
    IsIso ((supportedHypercohomology ℤ X.space Z.complement n).map
      (singularSheafAugmentation (X := X))) := by
  sorry

/-- The canonical identification of relative integral singular cohomology
with supported cohomology of the constant integral sheaf. -/
def integralThomToSupportedConstant (d : ℕ) :
    IntegralThomCohomology Z d ≅
      (supportedHypercohomology ℤ X.space Z.complement (2*(d : ℤ))).obj (constantPlus ℤ X.space) := by
  let n : ℤ := 2*(d : ℤ)
  have hindex : ComplexShape.embeddingUpNat.f (2*d) = n := by simp [n]
  letI := relativeIntegralUnit_quasiIso Z
  letI := singularAugment_supports_isIso Z n
  exact ((dualChainCochainComplex (relativeSupportChains Z)).extendHomologyIso
      ComplexShape.embeddingUpNat hindex).symm ≪≫
    asIso (homologyMap (relativeIntegralUnitOfSupports Z) n) ≪≫
    (asIso ((supportedHypercohomology ℤ X.space Z.complement n).map
      (singularSheafAugmentation (X := X)))).symm

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
