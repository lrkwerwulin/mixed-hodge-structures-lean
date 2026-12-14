import CodexAIGCSmoothSingularIntegrationAllNaturality
import CodexAIGCManifoldDeRhamSheafComplex

/-! The actual open-submanifold smooth singular cochain presheaf.
This construction asserts neither a sheaf condition nor a global-section
comparison quasi-isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def smoothSingularOpenCochainPresheaf :
    (Opens M)ᵒᵖ ⥤ CochainComplex (ModuleCat ℝ) ℕ where
  obj U := smoothSingularCochainComplex (M := (unop U : Opens M)) I
  map f := smoothSingularCochainPullback I I
    (Opens.inclusion (leOfHom f.unop)) (contMDiff_inclusion (leOfHom f.unop))
  map_id U := by
    change smoothSingularCochainPullback I I id contMDiff_id = _
    exact smoothSingularCochainPullback_id I
  map_comp f g := by
    exact smoothSingularCochainPullback_comp I I I
      (Opens.inclusion (leOfHom g.unop)) (contMDiff_inclusion (leOfHom g.unop))
      (Opens.inclusion (leOfHom f.unop)) (contMDiff_inclusion (leOfHom f.unop))

end CodexAIGC.MixedHodge.SmoothSingular
