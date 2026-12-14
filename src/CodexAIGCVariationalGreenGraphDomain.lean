import CodexAIGCVariationalGreenOperator
import CodexAIGCCompactResolventDecomposition

/-! Prepared/unverified. An actual graph-domain presentation of the operator
associated to a coercive form. The coordinate domain is E with its Hilbert
norm; its inclusion in ambient E is the injective Green operator. This does
not equip range Green with the inherited ambient norm or assume a bounded
ambient inverse. Geometric Sobolev realization is separate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.VariationalGreen
open CodexAIGC.MixedHodge.CompactResolvent
variable {V E : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The graph coordinate inclusion: ambient u=R f, graph coordinate f. -/
def domainInclusion (J : V →L[ℝ] E) (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a) :
    E →L[ℝ] E := green J a ha

/-- On the graph domain, Δ(R f)=f-R f. -/
def domainLaplacian (J : V →L[ℝ] E) (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a) :
    E →L[ℝ] E := 1 - green J a ha

lemma shifted_domain_identity (J : V →L[ℝ] E) (a : V →L[ℝ] V →L[ℝ] ℝ)
    (ha : IsCoercive a) (f : E) :
    (ContinuousLinearEquiv.refl ℝ E) f = domainInclusion J a ha f + domainLaplacian J a ha f := by
  change f = green J a ha f + (f - green J a ha f)
  abel

lemma graph_resolvent_eq_green (J : V →L[ℝ] E) (a : V →L[ℝ] V →L[ℝ] ℝ)
    (ha : IsCoercive a) :
    resolvent (domainInclusion J a ha) (ContinuousLinearEquiv.refl ℝ E) = green J a ha := by
  ext f
  rfl

lemma domain_laplacian_variational (J : V →L[ℝ] E) (a : V →L[ℝ] V →L[ℝ] ℝ)
    (ha : IsCoercive a) (f : E) (v : V) :
    inner ℝ (domainLaplacian J a ha f) (J v) =
      a ((formEquiv a ha).symm (J.adjoint f)) v - inner ℝ (green J a ha f) (J v) := by
  change inner ℝ (f - green J a ha f) (J v) = _
  rw [inner_sub_left, solution_variational]

/-- Finiteness comes from the derived compact Green resolvent. -/
theorem domain_kernel_finiteDimensional (J : V →L[ℝ] E) (a : V →L[ℝ] V →L[ℝ] ℝ)
    (ha : IsCoercive a) (hj : Function.Injective J) (hd : DenseRange J)
    (hc : IsCompactOperator J) :
    FiniteDimensional ℝ (LinearMap.ker (domainLaplacian J a ha).toLinearMap) := by
  apply finiteDimensional_kernel_of_compact_resolvent (domainInclusion J a ha)
    (domainLaplacian J a ha) (green_injective J a ha hj hd)
    (ContinuousLinearEquiv.refl ℝ E) (shifted_domain_identity J a ha)
  rw [graph_resolvent_eq_green]
  exact green_compact J a ha hc

/-- The actual graph operator has complementary kernel and range, derived
from coercivity, symmetric form, and compact form-domain inclusion. -/
theorem domain_kernel_range_isCompl (J : V →L[ℝ] E) (a : V →L[ℝ] V →L[ℝ] ℝ)
    (ha : IsCoercive a) (hs : ∀ u v, a u v = a v u)
    (hj : Function.Injective J) (hd : DenseRange J) (hc : IsCompactOperator J) :
    IsCompl ((LinearMap.ker (domainLaplacian J a ha).toLinearMap).map
      (domainInclusion J a ha).toLinearMap)
      (LinearMap.range (domainLaplacian J a ha).toLinearMap) := by
  apply kernel_range_isCompl (domainInclusion J a ha) (domainLaplacian J a ha)
    (green_injective J a ha hj hd) (ContinuousLinearEquiv.refl ℝ E)
    (shifted_domain_identity J a ha)
  · rw [graph_resolvent_eq_green]
    exact green_symmetric J a ha hs
  · rw [graph_resolvent_eq_green]
    exact green_compact J a ha hc

end CodexAIGC.MixedHodge.VariationalGreen
