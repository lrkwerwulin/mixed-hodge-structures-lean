import CodexAIGCPuncturedPullbackNormalizationCore20261130
import CodexAIGCHolomorphicPullbackForms

/-!
# Punctured pullback using the pre-existing holomorphic-form constructor

The original project already constructs pullback of holomorphic forms on
open sets in `CodexAIGC.HolomorphicPullbackForms.linear`. Apply that map to
the open set `O ∩ (X \ D)` and restrict to the exact source section domain
of the original punctured presheaf. The needed inclusion follows from the
boundary inverse-image equation of the same compact logarithmic pair map.

No new analytic existence assumption is introduced. This independent route
does not depend on the more general set-domain pullback candidate written
in this continuation.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
namespace PuncturedPullback.ExistingForms

/-- The actual punctured source domain lies in the inverse image of
the target punctured open set, by the boundary equation. -/
theorem domain_subset {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (O : Opens C.ambient.analytic.space) :
    ((Opens.comap P.map.hom O : Set E.ambient.analytic.space) ∩
      E.divisor.analytic.openComplement) ⊆
      (Opens.comap P.map.hom (O ⊓ C.divisor.analytic.openComplement) :
        Set E.ambient.analytic.space) := by
  intro y hy
  exact ⟨hy.1, PuncturedPullback.map_mem_openComplement P hy.2⟩

/-- Pull back on the target punctured open set and restrict to the
exact ambient-chart section domain used in `puncturedFormPresheaf`. -/
def sectionMap {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ) :
    Sections C.divisor.analytic O p →ₗ[ℂ]
      Sections E.divisor.analytic (Opens.comap P.map.hom O) p :=
  (formRestrict E.ambient.analytic (domain_subset P O) p).comp
    (CodexAIGC.HolomorphicPullbackForms.linear P.map P.holomorphic
      (O ⊓ C.divisor.analytic.openComplement) p)

/-- The original holomorphic-form coordinate formula gives exactly
the punctured normalization law, including the actual derivative. -/
theorem sectionMap_law {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ) :
    Law P O p (sectionMap P O p) := by
  intro a e g y hyO hyD he hg v
  have hz : e.val y ∈ chartDomain E.ambient.analytic
      ((Opens.comap P.map.hom O : Set E.ambient.analytic.space) ∩
        E.divisor.analytic.openComplement) e := by
    refine ⟨e.val.map_source he, ?_⟩
    change e.val.symm (e.val y) ∈ interior
      ((Opens.comap P.map.hom O : Set E.ambient.analytic.space) ∩
        E.divisor.analytic.openComplement)
    rw [e.val.left_inv he, ((Opens.comap P.map.hom O).isOpen.inter
      E.divisor.analytic.openComplement.isOpen).interior_eq]
    exact ⟨hyO, hyD⟩
  change (if e.val y ∈ chartDomain E.ambient.analytic
      ((Opens.comap P.map.hom O : Set E.ambient.analytic.space) ∩
        E.divisor.analytic.openComplement) e then
      (CodexAIGC.HolomorphicPullbackForms.linear P.map P.holomorphic
        (O ⊓ C.divisor.analytic.openComplement) p a).val e (e.val y)
      else 0) v = _
  rw [if_pos hz]
  exact CodexAIGC.HolomorphicPullbackForms.linear_law P.map P.holomorphic
    (O ⊓ C.divisor.analytic.openComplement) p a e g y
    ⟨hyO, PuncturedPullback.map_mem_openComplement P hyD⟩ he hg v

end PuncturedPullback.ExistingForms
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
