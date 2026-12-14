import CodexAIGCManifoldSmoothDifferentialForms
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! Genuine smooth cotangent sections give genuine global smooth one-forms.
The coordinate dictionary follows from actual singleton alternating maps
and their linear isometry, rather than an assumed bundle identification. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff

namespace ContinuousAlternatingMap
variable {𝕜 B F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B] {E₁ E₂ : B → Type*}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (Bundle.TotalSpace F₁ E₁)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (Bundle.TotalSpace F₂ E₂)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]

theorem inCoordinates_ofSubsingleton {x₀ x : B} (σ : E₁ x →L[𝕜] E₂ x) :
    inCoordinates F₁ F₂ x₀ x x₀ x
      (ofSubsingleton 𝕜 (E₁ x) (E₂ x) (0 : Fin 1) σ) =
      ofSubsingleton 𝕜 F₁ F₂ (0 : Fin 1)
        (ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ x₀ x x₀ x σ) := by
  ext v
  rfl
end ContinuousAlternatingMap

namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

abbrev CotangentFiber (x : M) := TangentSpace I x →L[ℝ] ℝ
abbrev SmoothCotangentSection :=
  ContMDiffSection I (E →L[ℝ] ℝ) ∞ (CotangentFiber (M := M) I)

theorem cotangent_oneForm_contMDiff (σ : SmoothCotangentSection (M := M) I) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun x => Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) x
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) (σ x))) := by
  intro x
  have hσ := (contMDiffAt_hom_bundle _).mp (σ.contMDiff x)
  apply (contMDiffAt_continuousAlternatingMap_bundle _).mpr
  refine ⟨hσ.1, ?_⟩
  simp_rw [ContinuousAlternatingMap.inCoordinates_ofSubsingleton]
  exact ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.contDiff).contDiffAt.comp_contMDiffAt hσ.2

def cotangentToOneForm : SmoothCotangentSection (M := M) I →ₗ[ℝ] SmoothForm (M := M) I 1 where
  toFun σ := ⟨fun x =>
    ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) (σ x),
    cotangent_oneForm_contMDiff I σ⟩
  map_add' σ τ := by
    apply ContMDiffSection.ext
    intro x
    rfl
  map_smul' c σ := by
    apply ContMDiffSection.ext
    intro x
    rfl

@[simp] theorem cotangentToOneForm_apply (σ : SmoothCotangentSection (M := M) I)
    (x : M) (v : Fin 1 → TangentSpace I x) :
    cotangentToOneForm I σ x v = σ x (v 0) := rfl

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
