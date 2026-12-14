import CodexAIGCManifoldOpenInverseChartDerivative
import CodexAIGCManifoldAmbientFormLocalPredicate

/-! Native smooth alternating-cotangent sections on an open submanifold
and smooth sections of the restricted ambient bundle have the same point
values. Both smoothness implications use the actual bundle coordinate
criterion and the derived inverse-chart derivative comparison. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
universe u
variable {E H M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

theorem openFormValues_smooth_iff_ambient (U : Opens M) (n : ℕ)
    (α : ∀ x : U, FormFiber (M := U) I n x) :
    ContMDiff I (I.prod 𝓘(ℝ,E [⋀^Fin n]→L[ℝ] ℝ)) ∞
      (fun x : U => Bundle.TotalSpace.mk' (E [⋀^Fin n]→L[ℝ] ℝ) x (α x)) ↔
    (ambientFormLocalPredicate I n).pred α := by
  have hc (x₀ : U) :
      (fun x : U => ContinuousAlternatingMap.inCoordinates
        (E₁ := (TangentSpace I : U → Type u)) (E₂ := Bundle.Trivial U ℝ)
        E ℝ x₀ x x₀ x (α x)) =ᶠ[𝓝 x₀]
      (fun x : U => ContinuousAlternatingMap.inCoordinates
        (E₁ := (TangentSpace I : M → Type u)) (E₂ := Bundle.Trivial M ℝ)
        E ℝ (x₀ : M) (x : M) (x₀ : M) (x : M) (α x)) := by
    filter_upwards [(isOpen_extChartAt_source (I := I) x₀).mem_nhds
      (mem_extChartAt_source x₀)] with x hx
    exact openAmbient_inCoordinates I n x₀ x hx (α x)
  constructor
  · intro hα x₀
    apply (contMDiffAt_continuousAlternatingMap_bundle _).mpr
    refine ⟨contMDiff_subtype_val x₀,?_⟩
    exact ((contMDiffAt_continuousAlternatingMap_bundle _).mp (hα x₀)).2
      |>.congr_of_eventuallyEq (hc x₀).symm
  · intro hα x₀
    apply (contMDiffAt_continuousAlternatingMap_bundle _).mpr
    refine ⟨contMDiffAt_id,?_⟩
    exact ((contMDiffAt_continuousAlternatingMap_bundle _).mp (hα x₀)).2
      |>.congr_of_eventuallyEq (hc x₀)

def openFormAmbientEquiv (U : Opens M) (n : ℕ) :
    SmoothForm (M := U) I n ≃
      {α : ∀ x : U, FormFiber (M := M) I n (x : M) //
        (ambientFormLocalPredicate I n).pred α} where
  toFun α := ⟨α,(openFormValues_smooth_iff_ambient I U n α).mp α.contMDiff⟩
  invFun α := ⟨α.1,(openFormValues_smooth_iff_ambient I U n α.1).mpr α.2⟩
  left_inv _α := smoothForm_ext I (fun _ => rfl)
  right_inv _α := Subtype.ext rfl

theorem openFormAmbientEquiv_apply (U : Opens M) (n : ℕ)
    (α : SmoothForm (M := U) I n) (x : U) :
    (openFormAmbientEquiv I U n α).1 x = α x := rfl

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
