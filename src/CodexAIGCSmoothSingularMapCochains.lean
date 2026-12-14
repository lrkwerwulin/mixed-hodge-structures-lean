import CodexAIGCSmoothSingularSmoothMaps
import CodexAIGCSmoothSingularCochainComplex
import CodexAIGCSimplicialCochainAssignments

/-! Smooth manifold maps give actual native chain maps and contravariant
dual cochain maps, with generator formulas from the coproduct backend. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Simplicial
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains
variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)

def smoothSingularChainMap (f : M → N) (hf : ContMDiff I J ∞ f) :
    smoothSingularChainComplex (M := M) I ⟶ smoothSingularChainComplex (M := N) J :=
  SSet.chainComplexMap (smoothSingularMap I J f hf) (ModuleCat.of ℝ ℝ)

def smoothSingularCochainPullback (f : M → N) (hf : ContMDiff I J ∞ f) :
    smoothSingularCochainComplex (M := N) J ⟶
      smoothSingularCochainComplex (M := M) I :=
  dualChainMap (smoothSingularChainMap I J f hf)

lemma smoothSingularChainMap_generator (f : M → N) (hf : ContMDiff I J ∞ f)
    (n : ℕ) (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n))) :
    ((smoothSingularChainMap I J f hf).f n).hom
        (simplexGenerator (smoothSingularSet I) n σ) =
      simplexGenerator (smoothSingularSet J) n
        ((smoothSingularMap I J f hf).app _ σ) := by
  have h := congrArg
    (fun u : ModuleCat.of ℝ ℝ ⟶ (smoothSingularChainComplex (M := N) J).X n =>
      u.hom 1)
    (SSet.ι_chainComplexMap_f (smoothSingularSet I) (smoothSingularSet J)
      (smoothSingularMap I J f hf) (ModuleCat.of ℝ ℝ) σ)
  simpa only [simplexGenerator, ModuleCat.hom_comp, LinearMap.comp_apply] using! h

lemma smoothSingularCochainPullback_generator (f : M → N) (hf : ContMDiff I J ∞ f)
    (n : ℕ) (φ : Module.Dual ℝ ((smoothSingularChainComplex (M := N) J).X n))
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n))) :
    (((smoothSingularChainMap I J f hf).f n).hom.dualMap φ)
        (simplexGenerator (smoothSingularSet I) n σ) =
      φ (simplexGenerator (smoothSingularSet J) n
        ((smoothSingularMap I J f hf).app _ σ)) := by
  change φ (((smoothSingularChainMap I J f hf).f n).hom
    (simplexGenerator (smoothSingularSet I) n σ)) = _
  rw [smoothSingularChainMap_generator]

lemma smoothSingularChainMap_id :
    smoothSingularChainMap (M := M) I I id contMDiff_id =
      𝟙 (smoothSingularChainComplex I) := by
  change ((SSet.chainComplexFunctor (ModuleCat.{0} ℝ)).obj (ModuleCat.of ℝ ℝ)).map
    (smoothSingularMap I I id contMDiff_id) = _
  rw [smoothSingularMap_id]
  exact ((SSet.chainComplexFunctor (ModuleCat.{0} ℝ)).obj
    (ModuleCat.of ℝ ℝ)).map_id (smoothSingularSet I)

lemma smoothSingularCochainPullback_id :
    smoothSingularCochainPullback (M := M) I I id contMDiff_id =
      𝟙 (smoothSingularCochainComplex I) := by
  unfold smoothSingularCochainPullback
  rw [smoothSingularChainMap_id,dualChainMap_id]
  rfl

section Composition
variable {P Q T : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace Q] [TopologicalSpace T] [ChartedSpace Q T]
  (K : ModelWithCorners ℝ P Q)

lemma smoothSingularChainMap_comp (f : M → N) (hf : ContMDiff I J ∞ f)
    (g : N → T) (hg : ContMDiff J K ∞ g) :
    smoothSingularChainMap I K (g ∘ f) (hg.comp hf) =
      smoothSingularChainMap I J f hf ≫ smoothSingularChainMap J K g hg := by
  change ((SSet.chainComplexFunctor (ModuleCat.{0} ℝ)).obj (ModuleCat.of ℝ ℝ)).map
    (smoothSingularMap I K (g ∘ f) (hg.comp hf)) = _
  rw [smoothSingularMap_comp I J K f hf g hg]
  exact ((SSet.chainComplexFunctor (ModuleCat.{0} ℝ)).obj
    (ModuleCat.of ℝ ℝ)).map_comp (smoothSingularMap I J f hf)
      (smoothSingularMap J K g hg)

lemma smoothSingularCochainPullback_comp (f : M → N) (hf : ContMDiff I J ∞ f)
    (g : N → T) (hg : ContMDiff J K ∞ g) :
    smoothSingularCochainPullback I K (g ∘ f) (hg.comp hf) =
      smoothSingularCochainPullback J K g hg ≫ smoothSingularCochainPullback I J f hf := by
  unfold smoothSingularCochainPullback
  rw [smoothSingularChainMap_comp I J K f hf g hg,dualChainMap_comp]

end Composition

end CodexAIGC.MixedHodge.SmoothSingular
