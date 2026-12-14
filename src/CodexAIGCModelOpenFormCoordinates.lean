import CodexAIGCManifoldOpenFormAmbientDictionary
import CodexAIGCLocalSmoothDifferentialForms
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Smooth coordinate-domain forms give actual native sections on the
open model submanifold. The alternating-bundle coordinate criterion is
used explicitly; no section smoothness is a constructor hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
open TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem modelAlternatingCoordinates (n : ℕ) (x₀ x : E)
    (α : E [⋀^Fin n]→L[ℝ] ℝ) :
    ContinuousAlternatingMap.inCoordinates
      (E₁ := (TangentSpace 𝓘(ℝ,E) : E → Type u)) (E₂ := Bundle.Trivial E ℝ)
      E ℝ x₀ x x₀ x α = α := by
  unfold ContinuousAlternatingMap.inCoordinates
  rw [TangentBundle.symmL_model_space]
  ext v
  simp [Bundle.Trivial.fiberBundle_trivializationAt',
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1

theorem modelRawForm_ambient_smooth (U : Opens E) (n : ℕ)
    (α : LocalDifferentialForms.SmoothFormOnRaw E U n) :
    (ambientFormLocalPredicate (M := E) 𝓘(ℝ,E) n).pred (fun x : U => α x) := by
  intro x₀
  apply (contMDiffAt_continuousAlternatingMap_bundle _).mpr
  refine ⟨contMDiff_subtype_val x₀,?_⟩
  simp only [modelAlternatingCoordinates]
  apply contMDiffAt_subtype_iff.mpr
  exact ((LocalDifferentialForms.rawForm_contDiffOn α).contDiffAt
    (U.isOpen.mem_nhds x₀.2)).contMDiffAt

def modelRawFormToNative (U : Opens E) (n : ℕ)
    (α : LocalDifferentialForms.SmoothFormOnRaw E U n) :
    SmoothForm (M := U) 𝓘(ℝ,E) n :=
  (openFormAmbientEquiv (M := E) 𝓘(ℝ,E) U n).symm
    ⟨fun x => α x,modelRawForm_ambient_smooth U n α⟩

theorem modelRawFormToNative_apply (U : Opens E) (n : ℕ)
    (α : LocalDifferentialForms.SmoothFormOnRaw E U n) (x : U) :
    modelRawFormToNative U n α x = α x := rfl

theorem modelNativeFormValues_contMDiff (U : Opens E) (n : ℕ)
    (α : SmoothForm (M := U) 𝓘(ℝ,E) n) :
    ContMDiff (M' := E [⋀^Fin n]→L[ℝ] ℝ)
      𝓘(ℝ,E) 𝓘(ℝ,E [⋀^Fin n]→L[ℝ] ℝ) ∞
      (fun x : U => (α x : E [⋀^Fin n]→L[ℝ] ℝ)) := by
  have h := (openFormAmbientEquiv (M := E) 𝓘(ℝ,E) U n α).2
  intro x₀
  have hc := ((contMDiffAt_continuousAlternatingMap_bundle _).mp (h x₀)).2
  simp only [modelAlternatingCoordinates] at hc
  apply hc.congr_of_eventuallyEq
  filter_upwards with x
  exact (openFormAmbientEquiv_apply (M := E) 𝓘(ℝ,E) U n α x).symm

def modelNativeFormExtension (U : Opens E) (n : ℕ)
    (α : SmoothForm (M := U) 𝓘(ℝ,E) n) : E → E [⋀^Fin n]→L[ℝ] ℝ :=
  by
    classical
    exact fun x => if hx : x ∈ U then α ⟨x,hx⟩ else 0

theorem modelNativeFormExtension_apply (U : Opens E) (n : ℕ)
    (α : SmoothForm (M := U) 𝓘(ℝ,E) n) (x : U) :
    modelNativeFormExtension U n α x = α x := by
  simp only [modelNativeFormExtension,dif_pos x.2]

theorem modelNativeFormExtension_contDiffOn (U : Opens E) (n : ℕ)
    (α : SmoothForm (M := U) 𝓘(ℝ,E) n) :
    ContDiffOn ℝ ∞ (modelNativeFormExtension U n α) U := by
  intro x hx
  have h := modelNativeFormValues_contMDiff U n α ⟨x,hx⟩
  have h' : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E [⋀^Fin n]→L[ℝ] ℝ) ∞
      (fun y : U => modelNativeFormExtension U n α y) ⟨x,hx⟩ := by
    simpa only [modelNativeFormExtension_apply] using h
  exact (contMDiffAt_subtype_iff.mp h').contDiffAt.contDiffWithinAt

def modelNativeFormToRaw (U : Opens E) (n : ℕ)
    (α : SmoothForm (M := U) 𝓘(ℝ,E) n) :
    LocalDifferentialForms.SmoothFormOnRaw E U n :=
  ⟨modelNativeFormExtension U n α,modelNativeFormExtension_contDiffOn U n α⟩

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
