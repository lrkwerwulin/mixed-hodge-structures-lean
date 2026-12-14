import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! Prepared/unverified. Infinite-dimensional variational Green operators.
Coercivity and compactness of the form-domain inclusion are analytic premises;
no finite dimension, desired inverse, or geometric Sobolev theorem is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace
namespace CodexAIGC.MixedHodge.VariationalGreen
variable {V E : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- This actual inverse is supplied by the proved native Lax–Milgram theorem. -/
def formEquiv (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a) : V ≃L[ℝ] V :=
  ha.continuousLinearEquivOfBilin

omit [CompleteSpace E] in
lemma formEquiv_pairing (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a) (u v : V) :
    inner ℝ (formEquiv a ha u) v = a u v :=
  ha.continuousLinearEquivOfBilin_apply u v

omit [CompleteSpace E] in
lemma formEquiv_symmetric (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a)
    (hs : ∀ u v, a u v = a v u) :
    (formEquiv a ha).toLinearEquiv.IsSymmetric := by
  intro u v
  change inner ℝ (formEquiv a ha u) v = inner ℝ u (formEquiv a ha v)
  rw [formEquiv_pairing, real_inner_comm (formEquiv a ha v) u, formEquiv_pairing]
  exact hs u v

omit [CompleteSpace E] in
lemma formInverse_symmetric (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a)
    (hs : ∀ u v, a u v = a v u) :
    (formEquiv a ha).toLinearEquiv.symm.IsSymmetric :=
  LinearMap.IsSymmetric.toLinearMap_symm (formEquiv_symmetric a ha hs)

/-- The ambient Green resolvent is built from the form solution and true adjoint. -/
def green (J : V →L[ℝ] E) (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a) :
    E →L[ℝ] E :=
  J.comp ((formEquiv a ha).symm.toContinuousLinearMap.comp J.adjoint)

lemma green_apply (J : V →L[ℝ] E) (a : V →L[ℝ] V →L[ℝ] ℝ)
    (ha : IsCoercive a) (f : E) :
    green J a ha f = J ((formEquiv a ha).symm (J.adjoint f)) := rfl

/-- The constructed form solution satisfies the genuine variational equation. -/
lemma solution_variational (J : V →L[ℝ] E) (a : V →L[ℝ] V →L[ℝ] ℝ)
    (ha : IsCoercive a) (f : E) (v : V) :
    a ((formEquiv a ha).symm (J.adjoint f)) v = inner ℝ f (J v) := by
  rw [← formEquiv_pairing a ha ((formEquiv a ha).symm (J.adjoint f)) v,
    (formEquiv a ha).apply_symm_apply]
  exact J.adjoint_inner_left v f

lemma green_symmetric (J : V →L[ℝ] E) (a : V →L[ℝ] V →L[ℝ] ℝ)
    (ha : IsCoercive a) (hs : ∀ u v, a u v = a v u) :
    (green J a ha).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (J ((formEquiv a ha).symm (J.adjoint x))) y =
    inner ℝ x (J ((formEquiv a ha).symm (J.adjoint y)))
  calc
    _ = inner ℝ ((formEquiv a ha).symm (J.adjoint x)) (J.adjoint y) :=
      (J.adjoint_inner_right _ _).symm
    _ = inner ℝ (J.adjoint x) ((formEquiv a ha).symm (J.adjoint y)) :=
      formInverse_symmetric a ha hs _ _
    _ = _ := J.adjoint_inner_left _ _

lemma adjoint_injective_of_denseRange (J : V →L[ℝ] E) (hd : DenseRange J) :
    Function.Injective J.adjoint := by
  apply LinearMap.ker_eq_bot.mp
  rw [← J.orthogonal_range]
  apply (LinearMap.range J.toLinearMap).topologicalClosure_eq_top_iff.mp
  exact Submodule.dense_iff_topologicalClosure_eq_top.mp hd

lemma green_injective (J : V →L[ℝ] E) (a : V →L[ℝ] V →L[ℝ] ℝ)
    (ha : IsCoercive a) (hj : Function.Injective J) (hd : DenseRange J) :
    Function.Injective (green J a ha) := by
  exact hj.comp ((formEquiv a ha).symm.injective.comp
    (adjoint_injective_of_denseRange J hd))

lemma green_compact (J : V →L[ℝ] E) (a : V →L[ℝ] V →L[ℝ] ℝ)
    (ha : IsCoercive a) (hc : IsCompactOperator J) :
    IsCompactOperator (green J a ha) := by
  exact hc.comp_clm ((formEquiv a ha).symm.toContinuousLinearMap.comp J.adjoint)

end CodexAIGC.MixedHodge.VariationalGreen

