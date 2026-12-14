import CodexAIGCManifoldZeroFormValues

/-! Closed genuine zero forms define globally locally constant functions.
Local constancy is transported from each actual open extended chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

theorem closedZeroForm_isLocallyConstant (α : SmoothForm (M := M) I 0)
    (hα : exteriorDerivative I α = 0) : IsLocallyConstant (manifoldZeroFormValue I α) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  let S := (extChartAt I x).source
  let T := (extChartAt I x).target
  let chartMap : S → T := fun y => ⟨extChartAt I x y,(extChartAt I x).map_source y.property⟩
  have hchart : Continuous chartMap := by
    apply Continuous.subtype_mk
    exact (continuousOn_extChartAt (I := I) x).restrict
  have hlocal := (closedZeroForm_chart_locallyConstant I α hα x).comp_continuous hchart
  have hfun : (fun z : T => manifoldZeroFormValue I α ((extChartAt I x).symm z)) ∘
      chartMap = (fun y : S => manifoldZeroFormValue I α y) := by
    funext y
    exact congrArg (manifoldZeroFormValue I α) ((extChartAt I x).left_inv y.property)
  rw [hfun] at hlocal
  let sx : S := ⟨x,mem_extChartAt_source x⟩
  obtain ⟨V,hV,hxV,hconst⟩ := hlocal.exists_open sx
  refine ⟨Subtype.val '' V,(isOpen_extChartAt_source (I := I) x).isOpenMap_subtype_val V hV,
    ⟨sx,hxV,rfl⟩,?_⟩
  intro y hy
  obtain ⟨sy,hsy,rfl⟩ := hy
  exact hconst sy hsy

def manifoldClosedZeroFunction :
    LinearMap.ker (exteriorDerivativeLinear (M := M) I 0) →ₗ[ℝ] LocallyConstant M ℝ where
  toFun α := ⟨manifoldZeroFormValue I α.val,closedZeroForm_isLocallyConstant I α.val α.property⟩
  map_add' α β := by
    apply LocallyConstant.ext
    intro x
    exact congrFun ((manifoldZeroFormValue I).map_add α.val β.val) x
  map_smul' r α := by
    apply LocallyConstant.ext
    intro x
    exact congrFun ((manifoldZeroFormValue I).map_smul r α.val) x

theorem manifoldClosedZeroFunction_injective :
    Function.Injective (manifoldClosedZeroFunction (M := M) I) := by
  intro α β h
  apply Subtype.ext
  apply manifoldZeroFormValue_injective I
  funext x
  exact LocallyConstant.congr_fun h x

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
