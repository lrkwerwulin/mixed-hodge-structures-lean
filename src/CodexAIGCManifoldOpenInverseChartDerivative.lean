import CodexAIGCManifoldOpenChartTransition
import CodexAIGCManifoldFormChartCoefficients

/-! Actual inverse-chart differentials and alternating-bundle coordinates
are compatible with the inherited manifold structure on an open subset. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Topology Bundle
open TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
universe u
variable {E H M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem openSubtype_extChartAt (U : Opens M) (x y : U) :
    extChartAt I (x : M) (y : M) = extChartAt I x y := rfl

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem openSubtype_extChartAt_symm (U : Opens M) (x : U)
    {z : E} (hz : z ∈ (extChartAt I x).target) :
    ((extChartAt I x).symm z : M) = (extChartAt I (x : M)).symm z := by
  have hx := (extChartAt I x).map_target hz
  have hxM : ((extChartAt I x).symm z : M) ∈ (extChartAt I (x : M)).source := by
    simpa only [extChartAt_source,Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_source,Set.mem_preimage] using hx
  have he : extChartAt I (x : M) ((extChartAt I x).symm z : M) = z := by
    rw [openSubtype_extChartAt]
    exact (extChartAt I x).right_inv hz
  have hzM := (extChartAt I (x : M)).map_source hxM
  rw [he] at hzM
  exact ((extChartAt I (x : M)).eq_symm_apply hxM hzM).mpr he

omit [IsManifold I ∞ M] in
theorem openSubtype_mfderiv_apply (U : Opens M) (x : U) (v : TangentSpace I x) :
    mfderiv I I (Subtype.val : U → M) x v = v := by
  rw [((contMDiff_subtype_val (I := I) (U := U) (n := ∞)).mdifferentiableAt (by simp)).mfderiv]
  have heq : writtenInExtChartAt I I x (Subtype.val : U → M) =ᶠ[𝓝 (extChartAt I x x)] id := by
    filter_upwards [(isOpen_extChartAt_target (I := I) x).mem_nhds
      (mem_extChartAt_target x)] with z hz
    change extChartAt I (x : M) ((extChartAt I x).symm z : M) = z
    rw [openSubtype_extChartAt]
    exact (extChartAt I x).right_inv hz
  rw [heq.fderivWithin_eq_of_nhds]
  simp only [I.range_eq_univ,fderivWithin_univ,fderiv_id]
  rfl

theorem openSubtype_inverseChartDerivative (U : Opens M) (x₀ x : U)
    (hx : x ∈ (extChartAt I x₀).source) (v : E) :
    mfderivWithin 𝓘(ℝ,E) I (extChartAt I (x₀ : M)).symm
      (Set.range I) (extChartAt I x₀ x) v =
    mfderivWithin 𝓘(ℝ,E) I (extChartAt I x₀).symm
      (Set.range I) (extChartAt I x₀ x) v := by
  have hz := (extChartAt I x₀).map_source hx
  have heq : (Subtype.val : U → M) ∘ (extChartAt I x₀).symm =ᶠ[𝓝 (extChartAt I x₀ x)]
      (extChartAt I (x₀ : M)).symm := by
    filter_upwards [(isOpen_extChartAt_target (I := I) x₀).mem_nhds hz] with z hz'
    exact openSubtype_extChartAt_symm I U x₀ hz'
  have hi : MDifferentiableAt 𝓘(ℝ,E) I (extChartAt I x₀).symm (extChartAt I x₀ x) := by
    simpa only [I.range_eq_univ,mdifferentiableWithinAt_univ] using
      (mdifferentiableWithinAt_extChartAt_symm (I := I) hz)
  have hc := mfderiv_comp (extChartAt I x₀ x)
    ((contMDiff_subtype_val (I := I) (U := U) (n := ∞)).mdifferentiableAt (by simp)) hi
  have hm := heq.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := I)
  rw [hc] at hm
  have hv := congrArg (fun f => f v) hm
  change mfderiv I I (Subtype.val : U → M)
    ((extChartAt I x₀).symm (extChartAt I x₀ x))
    (mfderiv 𝓘(ℝ,E) I (extChartAt I x₀).symm (extChartAt I x₀ x) v) = _ at hv
  rw [openSubtype_mfderiv_apply] at hv
  simp only [I.range_eq_univ,mfderivWithin_univ]
  exact hv.symm

theorem openAmbient_inCoordinates {U : Opens M} (n : ℕ) (x₀ x : U)
    (hx : x ∈ (extChartAt I x₀).source)
    (α : FormFiber (M := U) I n x) :
    ContinuousAlternatingMap.inCoordinates
      (E₁ := (TangentSpace I : U → Type u)) (E₂ := Bundle.Trivial U ℝ)
      E ℝ x₀ x x₀ x α =
    ContinuousAlternatingMap.inCoordinates
      (E₁ := (TangentSpace I : M → Type u)) (E₂ := Bundle.Trivial M ℝ)
      E ℝ (x₀ : M) (x : M) (x₀ : M) (x : M) α := by
  have hx' : x ∈ (chartAt H x₀).source := by
    simpa only [extChartAt_source] using hx
  have hxM : (x : M) ∈ (chartAt H (x₀ : M)).source := by
    simpa only [Opens.chartAt_eq,OpenPartialHomeomorph.subtypeRestr_source,
      Set.mem_preimage] using hx'
  unfold ContinuousAlternatingMap.inCoordinates
  rw [TangentBundle.symmL_trivializationAt hx',TangentBundle.symmL_trivializationAt hxM]
  ext v
  simp only [Bundle.Trivial.fiberBundle_trivializationAt',
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  exact (openSubtype_inverseChartDerivative I U x₀ x hx (v i)).symm

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
