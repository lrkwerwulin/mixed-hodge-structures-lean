import CodexAIGCSmoothSingularZeroIntegrationCycles

/-! The specific point-integration cycle map induces a genuine native
zeroth cohomology morphism. Its invertibility is proved from the actual
cycle map, with canonical inclusion and class-projection squares. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open scoped Manifold ContDiff
open CategoryTheory
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def zeroIntegrationNativeCyclesMap :
    (manifoldDeRhamComplex (M := M) I).cycles 0 ⟶
      (smoothSingularCochainComplex (M := M) I).cycles 0 :=
  ((manifoldDeRhamComplex (M := M) I).sc 0).moduleCatCyclesIso.hom ≫
    zeroIntegrationKernelMap I ≫
      ((smoothSingularCochainComplex (M := M) I).sc 0).moduleCatCyclesIso.inv

instance zeroIntegrationNativeCyclesMap_isIso :
    IsIso (zeroIntegrationNativeCyclesMap (M := M) I) := by
  unfold zeroIntegrationNativeCyclesMap
  infer_instance

lemma zeroIntegrationNativeCyclesMap_inclusion :
    zeroIntegrationNativeCyclesMap (M := M) I ≫
        (smoothSingularCochainComplex (M := M) I).iCycles 0 =
      (manifoldDeRhamComplex (M := M) I).iCycles 0 ≫ zeroIntegrationCochain I := by
  change zeroIntegrationNativeCyclesMap I ≫
      ((smoothSingularCochainComplex I).sc 0).iCycles =
    ((manifoldDeRhamComplex I).sc 0).iCycles ≫ zeroIntegrationCochain I
  simp only [zeroIntegrationNativeCyclesMap,Category.assoc,
    CategoryTheory.ShortComplex.moduleCatCyclesIso_inv_iCycles]
  rw [zeroIntegrationKernelSquare,
    CategoryTheory.ShortComplex.moduleCatCyclesIso_hom_i_assoc]

def zeroIntegrationHomologyMap :
    (manifoldDeRhamComplex (M := M) I).homology 0 ⟶
      (smoothSingularCochainComplex (M := M) I).homology 0 :=
  (CochainComplex.isoHomologyπ₀ (manifoldDeRhamComplex (M := M) I)).inv ≫
    zeroIntegrationNativeCyclesMap I ≫
      (CochainComplex.isoHomologyπ₀ (smoothSingularCochainComplex (M := M) I)).hom

instance zeroIntegrationHomologyMap_isIso :
    IsIso (zeroIntegrationHomologyMap (M := M) I) := by
  unfold zeroIntegrationHomologyMap
  infer_instance

def zeroIntegrationHomologyIso :
    (manifoldDeRhamComplex (M := M) I).homology 0 ≅
      (smoothSingularCochainComplex (M := M) I).homology 0 :=
  asIso (zeroIntegrationHomologyMap I)

lemma zeroIntegrationHomologyMap_projection :
    (manifoldDeRhamComplex (M := M) I).homologyπ 0 ≫ zeroIntegrationHomologyMap I =
      zeroIntegrationNativeCyclesMap I ≫
        (smoothSingularCochainComplex (M := M) I).homologyπ 0 := by
  change (CochainComplex.isoHomologyπ₀ (manifoldDeRhamComplex I)).hom ≫
      ((CochainComplex.isoHomologyπ₀ (manifoldDeRhamComplex I)).inv ≫
        zeroIntegrationNativeCyclesMap I ≫
          (CochainComplex.isoHomologyπ₀ (smoothSingularCochainComplex I)).hom) = _
  simp only [Iso.hom_inv_id_assoc]
  rfl

end CodexAIGC.MixedHodge.SmoothSingular
