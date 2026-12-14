import CodexAIGCCubeFaceSubdomainDifferential

/-! The inherited model-space charts identify the derivative of a
genuine open-submanifold map with the actual ambient derivative. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def modelOpenSmoothMap (U : Opens E) (V : Opens F) (g : E → F)
    (h : ∀ x : U, g x ∈ V) : U → V := fun x => ⟨g x,h x⟩

theorem modelOpenSmoothMap_contMDiff (U : Opens E) (V : Opens F) (g : E → F)
    (hg : ContDiff ℝ ∞ g) (h : ∀ x : U, g x ∈ V) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (modelOpenSmoothMap U V g h) := by
  apply (ContMDiff.subtypeVal_comp_iff V _).mp
  exact hg.contMDiff.comp contMDiff_subtype_val

theorem modelOpenSmoothMap_mfderiv (U : Opens E) (V : Opens F) (g : E → F)
    (hg : ContDiff ℝ ∞ g) (h : ∀ x : U, g x ∈ V) (x : U) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) (modelOpenSmoothMap U V g h) x = fderiv ℝ g x := by
  have ht := mfderiv_comp x
    ((contMDiff_subtype_val (I := 𝓘(ℝ,F)) (U := V) (n := ∞)).mdifferentiableAt (by simp))
    ((modelOpenSmoothMap_contMDiff U V g hg h).mdifferentiableAt (by simp))
  have hs := mfderiv_comp x (hg.contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := 𝓘(ℝ,E)) (U := U) (n := ∞)).mdifferentiableAt (by simp))
  have he : (Subtype.val : V → F) ∘ modelOpenSmoothMap U V g h =
      g ∘ (Subtype.val : U → E) := rfl
  rw [he, hs] at ht
  ext v
  have hv := congrArg (fun L => L v) ht
  simp only [mfderiv_eq_fderiv] at hv
  change fderiv ℝ g x (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) Subtype.val x v) =
    mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) Subtype.val (modelOpenSmoothMap U V g h x)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) (modelOpenSmoothMap U V g h) x v) at hv
  rw [openSubtype_mfderiv_apply, openSubtype_mfderiv_apply] at hv
  exact hv.symm

end CodexAIGC.MixedHodge.SmoothSingular
