import CodexAIGCSmoothSingularChartPaths
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! The genuine zero-cocycle condition is exactly local constancy. Chart
paths prove one direction; connected standard simplices prove the other.
This gives the actual native zeroth smooth singular cohomology model. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Topology
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

lemma isLocallyConstant_iff_smoothSingular_endpoints {T : Type} (f : M → T) :
    IsLocallyConstant f ↔
      ∀ σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk 1)),
        f (smoothSingularVertex σ 1) = f (smoothSingularVertex σ 0) := by
  constructor
  · intro h σ
    let γ := TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk 1)) σ.1
    exact (h.comp_continuous γ.continuous).apply_eq_of_preconnectedSpace
      (stdSimplex.vertex (S := ℝ) (1 : Fin 2))
      (stdSimplex.vertex (S := ℝ) (0 : Fin 2))
  · intro h
    apply (IsLocallyConstant.iff_exists_open f).mpr
    intro x
    obtain ⟨U,hx,hU⟩ := exists_local_smoothSingularPath I x
    refine ⟨U,U.isOpen,hx,?_⟩
    intro y hy
    obtain ⟨σ,h0,h1⟩ := hU ⟨y,hy⟩
    simpa only [h0,h1] using h σ

lemma smoothSingularZeroCochain_cocycle_iff_locallyConstant
    (φ : Module.Dual ℝ (((smoothSingularSet (M := M) I).chainComplex
      (ModuleCat.of ℝ ℝ)).X 0)) :
    (((smoothSingularSet (M := M) I).chainComplex
      (ModuleCat.of ℝ ℝ)).d 1 0).hom.dualMap φ = 0 ↔
      IsLocallyConstant (smoothSingularZeroCochainEquiv I φ) := by
  rw [smoothSingularZeroCochain_cocycle_iff_endpoints]
  exact (isLocallyConstant_iff_smoothSingular_endpoints I _).symm

def smoothSingularZeroCocycleSubmodule : Submodule ℝ
    (Module.Dual ℝ (((smoothSingularSet (M := M) I).chainComplex
      (ModuleCat.of ℝ ℝ)).X 0)) :=
  LinearMap.ker (((smoothSingularSet (M := M) I).chainComplex
    (ModuleCat.of ℝ ℝ)).d 1 0).hom.dualMap

def smoothSingularZeroCocycleLocallyConstantEquiv :
    smoothSingularZeroCocycleSubmodule (M := M) I ≃ₗ[ℝ] LocallyConstant M ℝ where
  toFun φ := ⟨smoothSingularZeroCochainEquiv I φ.1,
    (smoothSingularZeroCochain_cocycle_iff_locallyConstant I φ.1).mp φ.2⟩
  invFun f := ⟨(smoothSingularZeroCochainEquiv I).symm f,
    (smoothSingularZeroCochain_cocycle_iff_locallyConstant I _).mpr (by
      simpa only [LinearEquiv.apply_symm_apply] using! f.isLocallyConstant)⟩
  left_inv φ := by
    apply Subtype.ext
    exact (smoothSingularZeroCochainEquiv I).symm_apply_apply φ.1
  right_inv f := by
    apply LocallyConstant.ext
    intro x
    exact congrFun ((smoothSingularZeroCochainEquiv I).apply_symm_apply f) x
  map_add' _ _ := by
    apply LocallyConstant.ext
    intro x
    rfl
  map_smul' _ _ := by
    apply LocallyConstant.ext
    intro x
    rfl

def smoothSingularZeroLocallyConstantIso :
    (smoothSingularCochainComplex (M := M) I).homology 0 ≅
      ModuleCat.of ℝ (LocallyConstant M ℝ) := by
  refine (CochainComplex.isoHomologyπ₀ (smoothSingularCochainComplex (M := M) I)).symm ≪≫
    ((smoothSingularCochainComplex (M := M) I).sc 0).moduleCatCyclesIso ≪≫ ?_
  rw [CategoryTheory.ShortComplex.moduleCatLeftHomologyData_K]
  change ModuleCat.of ℝ (LinearMap.ker
    (((smoothSingularCochainComplex (M := M) I).d 0
      ((ComplexShape.up ℕ).next 0)).hom)) ≅ ModuleCat.of ℝ (LocallyConstant M ℝ)
  rw [ComplexShape.next_eq' (ComplexShape.up ℕ)
    (show (ComplexShape.up ℕ).Rel 0 1 from rfl)]
  change ModuleCat.of ℝ (smoothSingularZeroCocycleSubmodule I) ≅
    ModuleCat.of ℝ (LocallyConstant M ℝ)
  exact (smoothSingularZeroCocycleLocallyConstantEquiv I).toModuleIso

end CodexAIGC.MixedHodge.SmoothSingular
