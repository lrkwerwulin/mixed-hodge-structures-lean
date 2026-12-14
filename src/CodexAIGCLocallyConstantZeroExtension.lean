import CodexAIGCLocalClosedZeroLocallyConstant

/-! Actual extension representatives of locally constant domain functions.
They are smooth on the open domain and have zero within-domain derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Topology
open Filter
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def extendLocallyConstant {U : Set E} (f : LocallyConstant U ℝ) (x : E) : ℝ := by
  classical
  exact if hx : x ∈ U then f ⟨x,hx⟩ else 0

omit [NormedSpace ℝ E] in
@[simp] theorem extendLocallyConstant_on {U : Set E} (f : LocallyConstant U ℝ)
    (x : E) (hx : x ∈ U) : extendLocallyConstant f x = f ⟨x,hx⟩ := by
  classical
  simp only [extendLocallyConstant, dif_pos hx]

omit [NormedSpace ℝ E] in
theorem extendLocallyConstant_eventually {U : Set E} (hU : IsOpen U)
    (f : LocallyConstant U ℝ) (x : E) (hx : x ∈ U) :
    extendLocallyConstant f =ᶠ[𝓝 x] (fun _ => f ⟨x,hx⟩) := by
  let O : Set E := Subtype.val '' {y : U | f y = f ⟨x,hx⟩}
  have hO : IsOpen O := hU.isOpenMap_subtype_val _
    (f.isLocallyConstant.isOpen_fiber (f ⟨x,hx⟩))
  have hxO : x ∈ O := ⟨⟨x,hx⟩,rfl,rfl⟩
  filter_upwards [hO.mem_nhds hxO] with y hy
  rcases hy with ⟨z,hz,rfl⟩
  rw [extendLocallyConstant_on f z z.property]
  exact hz

theorem extendLocallyConstant_contDiffOn {U : Set E} (hU : IsOpen U)
    (f : LocallyConstant U ℝ) : ContDiffOn ℝ ∞ (extendLocallyConstant f) U := by
  intro x hx
  exact (contDiffAt_const.congr_of_eventuallyEq
    (extendLocallyConstant_eventually hU f x hx)).contDiffWithinAt

theorem extendLocallyConstant_fderivWithin {U : Set E} (hU : IsOpen U)
    (f : LocallyConstant U ℝ) (x : E) (hx : x ∈ U) :
    fderivWithin ℝ (extendLocallyConstant f) U x = 0 := by
  rw [(extendLocallyConstant_eventually hU f x hx).fderivWithin_eq_of_nhds,
    fderivWithin_fun_const]
  rfl

def rawLocallyConstantZeroForm {U : Set E} (hU : IsOpen U)
    (f : LocallyConstant U ℝ) : SmoothFormOnRaw E U 0 :=
  ⟨fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
      (extendLocallyConstant f x),
    ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).toContinuousLinearEquiv.contDiff
      (n := ∞)).comp_contDiffOn (extendLocallyConstant_contDiffOn hU f)⟩

end CodexAIGC.MixedHodge.LocalDifferentialForms
