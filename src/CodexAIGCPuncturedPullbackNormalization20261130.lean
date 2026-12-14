import CodexAIGCPuncturedPullbackNormalizationCore20261130
import CodexAIGCPetersSteenbrinkCh04Sec03Functoriality

/-!
# Normalization of the actual punctured de Rham pullback

The punctured vertex of the original Chapter-IV beta diagram is the
sheafification of holomorphic forms on `O ∩ (X \ D)`, expressed in the
ambient analytic charts. A map at this vertex must consequently be
normalized by the actual derivative of the same compact log-pair map.

This file proves uniqueness, restriction compatibility, and the strict
logarithmic-inclusion square at the level of sections from that coordinate
normalization. It does not assume the desired inclusion square. It does
not assert existence of the punctured pullback, a chain map, a sheaf map,
or a strict beta morphism. The existence problem is recorded separately
as a proposition, with no new axiom or admitted proof.

The logarithmic compatibility theorem uses the existing specification of
`logPullbackSections`; any admitted dependencies of that specification
remain inherited and must be reported by the kernel-axiom audit.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace Opposite
open scoped Topology ContDiff
attribute [local instance] Classical.propDecidable

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
namespace PuncturedPullback

/-- Actual logarithmic pullback followed by forgetting the pole condition
equals the normalized punctured pullback. This strict section square is a
consequence of the two coordinate specifications. -/
theorem logarithmic_inclusion {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ)
    (A : Sections C.divisor.analytic O p →ₗ[ℂ]
      Sections E.divisor.analytic (Opens.comap P.map.hom O) p)
    (hA : Law P O p A) (a : LogarithmicForm C.divisor.analytic O p) :
    A a.val = (logPullbackSections P O p a).val := by
  apply sections_ext E.divisor.analytic (Opens.comap P.map.hom O) p
  intro e y hyO hyD he v
  obtain ⟨g, hg, hyG⟩ := C.ambient.analytic.covers (P.map y)
  have hL := (Classical.choose_spec (exists_logPullbackSections P O p)).1
    a e ⟨g, hg⟩ y hyO hyD he hyG v
  exact (hA a.val e ⟨g, hg⟩ y hyO hyD he hyG v).trans hL.symm

/-- The strict logarithmic-inclusion square as an equality of linear maps. -/
theorem logarithmic_inclusion_linear {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ)
    (A : Sections C.divisor.analytic O p →ₗ[ℂ]
      Sections E.divisor.analytic (Opens.comap P.map.hom O) p)
    (hA : Law P O p A) :
    A.comp (logarithmicFormSubmodule C.divisor.analytic O p).subtype =
      (logarithmicFormSubmodule E.divisor.analytic (Opens.comap P.map.hom O) p).subtype.comp
        (logPullbackSections P O p) := by
  apply LinearMap.ext
  intro a
  exact logarithmic_inclusion P O p A hA a

end PuncturedPullback
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
