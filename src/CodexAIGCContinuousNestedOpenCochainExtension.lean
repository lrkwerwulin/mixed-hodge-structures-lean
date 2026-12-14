import CodexAIGCContinuousOpenCochainExtension
import CodexAIGCContinuousCochainSheafAugmentation
import Mathlib.Topology.Sheaves.Flasque

/-! Extension of actual cochain assignments across nested open domains. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.ContinuousSingular
open NativeSingularCochains
variable {M : Type} [TopologicalSpace M]

def continuousNestedOpenCochainExtension (U V : Opens M) (n : ℕ)
    (φ : Module.Dual ℝ ((continuousNativeChains U).X n)) :
    Module.Dual ℝ ((continuousNativeChains V).X n) :=
  (((openContinuousCochainPullback (Subtype.val : V → M)
    continuous_subtype_val).f n).hom) (continuousOpenCochainExtension U n φ)

lemma continuousNestedOpenCochainExtension_restrict (U V : Opens M) (h : U ≤ V) (n : ℕ)
    (φ : Module.Dual ℝ ((continuousNativeChains U).X n)) :
    (((openContinuousCochainPullback (Opens.inclusion h)
      (continuous_inclusion h)).f n).hom)
      (continuousNestedOpenCochainExtension U V n φ) = φ := by
  have hh := congrArg (fun f => (f.f n).hom (continuousOpenCochainExtension U n φ))
    (openContinuousCochainPullback_comp (Opens.inclusion h)
      (continuous_inclusion h) (Subtype.val : V → M) continuous_subtype_val)
  exact hh.symm.trans (continuousOpenCochainExtension_restrict U n φ)

lemma continuousSingularRawRestriction_surjective (U V : Opens M) (h : U ≤ V) (n : ℕ) :
    Function.Surjective
      (((continuousCochainPresheafComplex ℝ M).X n).map (homOfLE h).op) := by
  intro φ
  exact ⟨continuousNestedOpenCochainExtension U V n φ,
    continuousNestedOpenCochainExtension_restrict U V h n φ⟩

instance continuousSingularRawPresheaf_isFlasque (n : ℕ) :
    TopCat.Presheaf.IsFlasque ((continuousCochainPresheafComplex ℝ M).X n) := by
  constructor
  intro U V i
  apply (ModuleCat.epi_iff_surjective _).2
  exact continuousSingularRawRestriction_surjective V.unop U.unop i.unop.le n

end CodexAIGC.MixedHodge.ContinuousSingular
