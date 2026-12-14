import CodexAIGCManifoldDeRhamPullback

/-! Forms on the native top open submanifold are canonically the actual
global forms, through smooth inverse maps rather than identifying carriers. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def manifoldTopOpenLift : M → (⊤ : Opens M) := fun x => ⟨x,Set.mem_univ x⟩

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem manifoldTopOpenLift_contMDiff :
    ContMDiff I I ∞ (manifoldTopOpenLift (M := M)) := by
  apply (ContMDiff.subtypeVal_comp_iff (⊤ : Opens M) _).mp
  exact contMDiff_id

def manifoldTopOpenFormEquiv (n : ℕ) :
    SmoothForm (M := (⊤ : Opens M)) I n ≃ₗ[ℝ] SmoothForm (M := M) I n :=
  { pullbackLinear I I n (manifoldTopOpenLift (M := M))
      (manifoldTopOpenLift_contMDiff (M := M) I) with
    invFun := pullback I I (Subtype.val : (⊤ : Opens M) → M) contMDiff_subtype_val
    left_inv := by
      intro α
      have h : manifoldTopOpenLift (M := M) ∘
          (Subtype.val : (⊤ : Opens M) → M) = id := by
        funext x; exact Subtype.ext rfl
      change pullback I I (Subtype.val : (⊤ : Opens M) → M) contMDiff_subtype_val
        (pullback I I (manifoldTopOpenLift (M := M))
          (manifoldTopOpenLift_contMDiff (M := M) I) α) = α
      rw [← pullback_comp I I I]
      simpa only [h] using pullback_id I α
    right_inv := by
      intro α
      have h : (Subtype.val : (⊤ : Opens M) → M) ∘
          manifoldTopOpenLift (M := M) = id := rfl
      change pullback I I (manifoldTopOpenLift (M := M))
        (manifoldTopOpenLift_contMDiff (M := M) I)
        (pullback I I (Subtype.val : (⊤ : Opens M) → M) contMDiff_subtype_val α) = α
      rw [← pullback_comp I I I]
      simpa only [h] using pullback_id I α }

theorem manifoldTopOpenFormEquiv_exteriorDerivative (n : ℕ)
    (α : SmoothForm (M := (⊤ : Opens M)) I n) :
    manifoldTopOpenFormEquiv I (n+1) (exteriorDerivative I α) =
      exteriorDerivative I (manifoldTopOpenFormEquiv I n α) :=
  (exteriorDerivative_pullback I I (manifoldTopOpenLift (M := M))
    (manifoldTopOpenLift_contMDiff (M := M) I) α).symm

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
