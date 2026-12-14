import CodexAIGCSmoothSingularOpenCochainExtension
import CodexAIGCSmoothSingularIntegrationSheafification
import Mathlib.Topology.Sheaves.Flasque

/-! Extension of actual cochain assignments across nested open domains. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

def nestedOpenCochainExtension (U V : Opens M) (n : ℕ)
    (φ : Module.Dual ℝ ((smoothSingularChainComplex (M := U) I).X n)) :
    Module.Dual ℝ ((smoothSingularChainComplex (M := V) I).X n) :=
  (((smoothSingularCochainPullback I I (Subtype.val : V → M)
    contMDiff_subtype_val).f n).hom) (openCochainExtension I U n φ)

lemma nestedOpenCochainExtension_restrict (U V : Opens M) (h : U ≤ V) (n : ℕ)
    (φ : Module.Dual ℝ ((smoothSingularChainComplex (M := U) I).X n)) :
    (((smoothSingularCochainPullback I I (Opens.inclusion h)
      (contMDiff_inclusion h)).f n).hom)
      (nestedOpenCochainExtension I U V n φ) = φ := by
  have hh := congrArg (fun f => (f.f n).hom (openCochainExtension I U n φ))
    (smoothSingularCochainPullback_comp I I I (Opens.inclusion h)
      (contMDiff_inclusion h) (Subtype.val : V → M) contMDiff_subtype_val)
  exact hh.symm.trans (openCochainExtension_restrict I U n φ)

lemma smoothSingularRawRestriction_surjective (U V : Opens M) (h : U ≤ V) (n : ℕ) :
    Function.Surjective
      (((smoothSingularPresheafComplex (M := M) I).X n).map (homOfLE h).op) := by
  intro φ
  exact ⟨nestedOpenCochainExtension I U V n φ,
    nestedOpenCochainExtension_restrict I U V h n φ⟩

instance smoothSingularRawPresheaf_isFlasque (n : ℕ) :
    TopCat.Presheaf.IsFlasque ((smoothSingularPresheafComplex (M := M) I).X n) := by
  constructor
  intro U V i
  apply (ModuleCat.epi_iff_surjective _).2
  exact smoothSingularRawRestriction_surjective I V.unop U.unop i.unop.le n

end CodexAIGC.MixedHodge.SmoothSingular
