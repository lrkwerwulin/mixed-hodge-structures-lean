import CodexAIGCCompactResolventFredholm

/-! Compact symmetric resolvents on a graph domain. No geometric compactness
or elliptic regularity is supplied by this module. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace
namespace CodexAIGC.MixedHodge.CompactResolvent
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def harmonicSpace (R : E →L[ℝ] E) : Submodule ℝ E :=
  Module.End.eigenspace R.toLinearMap 1

def harmonicComplementOperator (R : E →L[ℝ] E) (hs : R.toLinearMap.IsSymmetric) :
    (harmonicSpace R)ᗮ →L[ℝ] (harmonicSpace R)ᗮ :=
  R.restrict (hs.invariant_orthogonalComplement_eigenspace 1)

lemma harmonicComplementOperator_compact (R : E →L[ℝ] E)
    (hs : R.toLinearMap.IsSymmetric) (hc : IsCompactOperator R) :
    IsCompactOperator (harmonicComplementOperator R hs) :=
  hc.restrict' (hs.invariant_orthogonalComplement_eigenspace 1)

omit [CompleteSpace E] in
lemma harmonicComplementOperator_eigenspace_one (R : E →L[ℝ] E)
    (hs : R.toLinearMap.IsSymmetric) :
    Module.End.eigenspace (harmonicComplementOperator R hs).toLinearMap 1 = ⊥ := by
  exact Module.End.eigenspace_restrict_eq_bot
    (hs.invariant_orthogonalComplement_eigenspace 1)
    (harmonicSpace R).orthogonal_disjoint

lemma harmonicComplement_one_sub_surjective (R : E →L[ℝ] E)
    (hs : R.toLinearMap.IsSymmetric) (hc : IsCompactOperator R) :
    Function.Surjective (1 - harmonicComplementOperator R hs :
      (harmonicSpace R)ᗮ →L[ℝ] (harmonicSpace R)ᗮ) :=
  (compact_one_sub_bijective _ (harmonicComplementOperator_compact R hs hc)
    (harmonicComplementOperator_eigenspace_one R hs)).2

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma solve_delta_on_harmonicComplement (j Δ : X →L[ℝ] E)
    (A : X ≃L[ℝ] E) (hA : ∀ x, A x = j x + Δ x)
    (hs : (resolvent j A).toLinearMap.IsSymmetric)
    (hc : IsCompactOperator (resolvent j A))
    (y : E) (hy : y ∈ (harmonicSpace (resolvent j A))ᗮ) :
    ∃ x : X, Δ x = y := by
  obtain ⟨z, hz⟩ := harmonicComplement_one_sub_surjective (resolvent j A) hs hc ⟨y, hy⟩
  refine ⟨A.symm (z : E), solve_delta_of_resolvent_equation j Δ A hA y z ?_⟩
  exact congrArg Subtype.val hz

omit [CompleteSpace E] in
lemma delta_mem_harmonicComplement (j Δ : X →L[ℝ] E)
    (A : X ≃L[ℝ] E) (hA : ∀ x, A x = j x + Δ x)
    (hs : (resolvent j A).toLinearMap.IsSymmetric) (x : X) :
    Δ x ∈ (harmonicSpace (resolvent j A))ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro u hu
  have hu' : resolvent j A u = u := by
    have h := Module.End.mem_eigenspace_iff.mp hu
    change resolvent j A u = (1 : ℝ) • u at h
    simpa only [one_smul] using h
  have hr : resolvent j A (A x) = j x := by
    rw [resolvent_apply, A.symm_apply_apply]
  have hi := hs (A x) u
  change inner ℝ (resolvent j A (A x)) u = inner ℝ (A x) (resolvent j A u) at hi
  rw [hr, hu', hA, inner_add_left] at hi
  have hi' : inner ℝ (j x) u + inner ℝ (Δ x) u = inner ℝ (j x) u + 0 := by
    simpa only [add_zero] using hi.symm
  exact add_left_cancel hi'

/-- Closed range is derived, not supplied as an input. -/
lemma delta_range_eq_harmonicComplement (j Δ : X →L[ℝ] E)
    (A : X ≃L[ℝ] E) (hA : ∀ x, A x = j x + Δ x)
    (hs : (resolvent j A).toLinearMap.IsSymmetric)
    (hc : IsCompactOperator (resolvent j A)) :
    LinearMap.range Δ.toLinearMap = (harmonicSpace (resolvent j A))ᗮ := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    exact delta_mem_harmonicComplement j Δ A hA hs x
  · intro y hy
    obtain ⟨x, hx⟩ := solve_delta_on_harmonicComplement j Δ A hA hs hc y hy
    exact ⟨x, hx⟩

end CodexAIGC.MixedHodge.CompactResolvent


