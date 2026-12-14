import CodexAIGCSmoothSingularZeroLocallyConstant
import CodexAIGCManifoldDeRhamZeroCohomology

/-! Actual zero integration carries closed zero forms to genuine smooth
singular zero cocycles. The local-constant dictionaries prove that this
specific cycle map, not a separately chosen identification, is invertible. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open scoped Manifold ContDiff
open CategoryTheory
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

lemma zeroIntegration_closed (α : SmoothForm (M := M) I 0)
    (hα : exteriorDerivative I α = 0) :
    (((smoothSingularSet (M := M) I).chainComplex
      (ModuleCat.of ℝ ℝ)).d 1 0).hom.dualMap (zeroIntegrationLinear I α) = 0 := by
  have h := congrArg
    (fun u : (manifoldDeRhamComplex (M := M) I).X 0 ⟶
        (smoothSingularCochainComplex (M := M) I).X 1 => u.hom α)
    (integration_zero_one_comm I)
  change (((smoothSingularSet (M := M) I).chainComplex
    (ModuleCat.of ℝ ℝ)).d 1 0).hom.dualMap (zeroIntegrationLinear I α) =
      oneIntegrationLinear I (exteriorDerivative I α) at h
  rw [hα,map_zero] at h
  exact h

def zeroIntegrationCyclesLinear :
    LinearMap.ker (exteriorDerivativeLinear (M := M) I 0) →ₗ[ℝ]
      smoothSingularZeroCocycleSubmodule (M := M) I :=
  ((zeroIntegrationLinear (M := M) I).comp
    (LinearMap.ker (exteriorDerivativeLinear (M := M) I 0)).subtype).codRestrict
      (smoothSingularZeroCocycleSubmodule (M := M) I) (by
        intro α
        change (((smoothSingularSet (M := M) I).chainComplex
          (ModuleCat.of ℝ ℝ)).d 1 0).hom.dualMap
            (zeroIntegrationLinear (M := M) I α.1) = 0
        exact zeroIntegration_closed (M := M) I α.1 α.2)

def zeroIntegrationCyclesEquiv :
    LinearMap.ker (exteriorDerivativeLinear (M := M) I 0) ≃ₗ[ℝ]
      smoothSingularZeroCocycleSubmodule (M := M) I :=
  (manifoldClosedZeroLocallyConstantEquiv I).trans
    (smoothSingularZeroCocycleLocallyConstantEquiv I).symm

lemma zeroIntegrationCyclesEquiv_toLinearMap :
    (zeroIntegrationCyclesEquiv (M := M) I).toLinearMap = zeroIntegrationCyclesLinear I := by
  apply LinearMap.ext
  intro α
  apply (smoothSingularZeroCocycleLocallyConstantEquiv I).injective
  simp only [zeroIntegrationCyclesEquiv, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  apply LocallyConstant.ext
  intro x
  change manifoldZeroFormValue I α x =
    smoothSingularZeroCochainEquiv I (zeroIntegrationLinear I α) x
  exact (congrFun (smoothSingularZeroCochainEquiv_integration I α) x).symm

def zeroIntegrationCyclesModuleMap :
    ModuleCat.of ℝ (LinearMap.ker (exteriorDerivativeLinear (M := M) I 0)) ⟶
      ModuleCat.of ℝ (smoothSingularZeroCocycleSubmodule (M := M) I) :=
  ModuleCat.ofHom (X := LinearMap.ker (exteriorDerivativeLinear (M := M) I 0))
    (Y := smoothSingularZeroCocycleSubmodule (M := M) I) (zeroIntegrationCyclesLinear I)

instance zeroIntegrationCyclesModuleMap_isIso :
    IsIso (zeroIntegrationCyclesModuleMap (M := M) I) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (zeroIntegrationCyclesLinear (M := M) I)
  rw [←zeroIntegrationCyclesEquiv_toLinearMap]
  exact (zeroIntegrationCyclesEquiv I).bijective

def zeroDeRhamNativeKernelEquiv :
    LinearMap.ker (((manifoldDeRhamComplex (M := M) I).sc 0).g.hom) ≃ₗ[ℝ]
      LinearMap.ker (exteriorDerivativeLinear (M := M) I 0) where
  toFun α := ⟨α.1,by
    have h := α.2
    change ((manifoldDeRhamComplex I).d 0 ((ComplexShape.up ℕ).next 0)).hom α.1 = 0 at h
    rw [ComplexShape.next_eq' (ComplexShape.up ℕ)
      (show (ComplexShape.up ℕ).Rel 0 1 from rfl),manifoldDeRhamComplex_d] at h
    exact h⟩
  invFun α := ⟨α.1,by
    change ((manifoldDeRhamComplex I).d 0 ((ComplexShape.up ℕ).next 0)).hom α.1 = 0
    rw [ComplexShape.next_eq' (ComplexShape.up ℕ)
      (show (ComplexShape.up ℕ).Rel 0 1 from rfl),manifoldDeRhamComplex_d]
    exact α.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def zeroSmoothSingularNativeKernelEquiv :
    LinearMap.ker (((smoothSingularCochainComplex (M := M) I).sc 0).g.hom) ≃ₗ[ℝ]
      smoothSingularZeroCocycleSubmodule (M := M) I where
  toFun φ := ⟨φ.1,by
    have h := φ.2
    change ((smoothSingularCochainComplex I).d 0 ((ComplexShape.up ℕ).next 0)).hom φ.1 = 0 at h
    rw [ComplexShape.next_eq' (ComplexShape.up ℕ)
      (show (ComplexShape.up ℕ).Rel 0 1 from rfl)] at h
    exact h⟩
  invFun φ := ⟨φ.1,by
    change ((smoothSingularCochainComplex I).d 0 ((ComplexShape.up ℕ).next 0)).hom φ.1 = 0
    rw [ComplexShape.next_eq' (ComplexShape.up ℕ)
      (show (ComplexShape.up ℕ).Rel 0 1 from rfl)]
    exact φ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def zeroIntegrationNativeKernelEquiv :
    LinearMap.ker (((manifoldDeRhamComplex (M := M) I).sc 0).g.hom) ≃ₗ[ℝ]
      LinearMap.ker (((smoothSingularCochainComplex (M := M) I).sc 0).g.hom) :=
  ((zeroDeRhamNativeKernelEquiv I).trans (zeroIntegrationCyclesEquiv I)).trans
    (zeroSmoothSingularNativeKernelEquiv I).symm

def zeroIntegrationKernelMap :
    ((manifoldDeRhamComplex (M := M) I).sc 0).moduleCatLeftHomologyData.K ⟶
      ((smoothSingularCochainComplex (M := M) I).sc 0).moduleCatLeftHomologyData.K :=
  (LinearEquiv.toModuleIso (R := ℝ)
    (X₁ := LinearMap.ker (((manifoldDeRhamComplex (M := M) I).sc 0).g.hom))
    (X₂ := LinearMap.ker (((smoothSingularCochainComplex (M := M) I).sc 0).g.hom))
    (zeroIntegrationNativeKernelEquiv I)).hom

instance zeroIntegrationKernelMap_isIso :
    IsIso (zeroIntegrationKernelMap (M := M) I) := by
  unfold zeroIntegrationKernelMap
  infer_instance

lemma zeroIntegrationKernelSquare :
    zeroIntegrationKernelMap (M := M) I ≫
        ((smoothSingularCochainComplex (M := M) I).sc 0).moduleCatLeftHomologyData.i =
      ((manifoldDeRhamComplex (M := M) I).sc 0).moduleCatLeftHomologyData.i ≫
        zeroIntegrationCochain I := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  change ((zeroIntegrationCyclesEquiv I) (zeroDeRhamNativeKernelEquiv I α)).1 =
    zeroIntegrationLinear I α.1
  change (((zeroIntegrationCyclesEquiv I).toLinearMap)
    (zeroDeRhamNativeKernelEquiv I α)).1 = _
  rw [zeroIntegrationCyclesEquiv_toLinearMap]
  rfl

end CodexAIGC.MixedHodge.SmoothSingular
