import CodexAIGCPuncturedPullbackExistenceCore20261130
import CodexAIGCPuncturedPullbackNormalization20261130

/-!
# Constructed pullback on the actual punctured-form section spaces

The linear maps in this file reuse the original project's holomorphic
pullback on open sets, followed by restriction to the actual punctured
section domain. Their restriction, differential and logarithmic inclusion
laws no longer require an existential punctured pullback assumption.
The logarithmic comparison still inherits the existing
`exists_logPullbackSections` dependency, as its statement uses that
specified Chapter-IV logarithmic map. The optional general set-domain
pullback from this continuation is not a dependency of this construction.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace Opposite

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
namespace PuncturedPullback

/-- The strict logarithmic-inclusion square for the constructed map,
proved through the shared derivative formula. -/
theorem sectionMap_logarithmic_inclusion {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ)
    (a : LogarithmicForm C.divisor.analytic O p) :
    sectionMap P O p a.val = (logPullbackSections P O p a).val :=
  logarithmic_inclusion P O p (sectionMap P O p) (sectionMap_law P O p) a

theorem sectionMap_logarithmic_inclusion_linear {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ) :
    (sectionMap P O p).comp (logarithmicFormSubmodule C.divisor.analytic O p).subtype =
      (logarithmicFormSubmodule E.divisor.analytic (Opens.comap P.map.hom O) p).subtype.comp
        (logPullbackSections P O p) :=
  logarithmic_inclusion_linear P O p (sectionMap P O p) (sectionMap_law P O p)

end PuncturedPullback
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
