import CodexAIGCSmoothSingularOpenCochainPresheaf

/-! Actual integration is a natural transformation of open-submanifold
cochain presheaves. Neither presheaf is declared a sheaf by this construction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def manifoldOpenDeRhamCochainPresheaf :
    (Opens M)ᵒᵖ ⥤ CochainComplex (ModuleCat ℝ) ℕ where
  obj U := manifoldDeRhamComplex (M := (unop U : Opens M)) I
  map f := manifoldDeRhamPullback I I
    (Opens.inclusion (leOfHom f.unop)) (contMDiff_inclusion (leOfHom f.unop))
  map_id U := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    exact pullback_id I α
  map_comp f g := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    exact pullback_comp I I I
      (Opens.inclusion (leOfHom g.unop)) (contMDiff_inclusion (leOfHom g.unop))
      (Opens.inclusion (leOfHom f.unop)) (contMDiff_inclusion (leOfHom f.unop)) α

def openIntegrationNatTrans :
    manifoldOpenDeRhamCochainPresheaf (M := M) I ⟶
      smoothSingularOpenCochainPresheaf (M := M) I where
  app U := integrationCochainMap (M := (unop U : Opens M)) I
  naturality U V f := by
    exact (integrationCochainMap_naturality I I
      (Opens.inclusion (leOfHom f.unop)) (contMDiff_inclusion (leOfHom f.unop))).symm

end CodexAIGC.MixedHodge.SmoothSingular
