import CodexAIGCRationalHodgePages

/-! The defining graded differential strictness of a normalized mixed Hodge
complex implies actual E0 differential strictness after scalar extension. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open Complexification

theorem quotientStrict_of_subspace_eq {V U : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]
    (F : DecreasingFiltration ℂ (Carrier V)) (G : DecreasingFiltration ℂ (Carrier U))
    (P Q : Submodule ℚ V) (P' Q' : Submodule ℚ U)
    (A B : Submodule ℚ V) (A' B' : Submodule ℚ U)
    (hA : A=P) (hB : B=Q) (hA' : A'=P') (hB' : B'=Q')
    (f : V →ₗ[ℚ] U) (hfP : ∀ x, x ∈ P → f x ∈ P')
    (hfQ : ∀ x, x ∈ Q → f x ∈ Q')
    (hfA : ∀ x, x ∈ A → f x ∈ A') (hfB : ∀ x, x ∈ B → f x ∈ B') (p : ℤ)
    (hs : FilteredLinearMap.Strict ((gradedMap P Q P' Q' f hfP hfQ).baseChange ℂ)
      (FilteredRationalCochainComplex.quotientDirectHodgeStep F P Q p)
      (FilteredRationalCochainComplex.quotientDirectHodgeStep G P' Q' p)) :
    FilteredLinearMap.Strict ((gradedMap A B A' B' f hfA hfB).baseChange ℂ)
      (FilteredRationalCochainComplex.quotientDirectHodgeStep F A B p)
      (FilteredRationalCochainComplex.quotientDirectHodgeStep G A' B' p) := by
  subst A
  subst B
  subst A'
  subst B'
  exact hs

namespace NormalizedRationalMixedHodgeComplex

theorem eZeroDifferential_strict (H : NormalizedRationalMixedHodgeComplex.{u}) (a n p : ℤ) :
    FilteredLinearMap.Strict ((H.filtered.spectralDifferential 0 a n).baseChange ℂ)
      ((H.filtered.pageDirectHodge 0 a n).step p)
      ((H.filtered.pageDirectHodge 0 (a-(0:ℕ)) (n+1)).step p) := by
  unfold FilteredRationalCochainComplex.spectralDifferential
    FilteredRationalCochainComplex.pageDirectHodge
  change FilteredLinearMap.Strict
    ((gradedMap (H.filtered.spectralCycles 0 a n) (H.filtered.spectralBoundaries 0 a n)
      (H.filtered.spectralCycles 0 (a-(0:ℕ)) (n+1))
      (H.filtered.spectralBoundaries 0 (a-(0:ℕ)) (n+1))
      (H.filtered.complex.d n (n+1)).hom
      (H.filtered.differential_preserves_spectralCycles 0 a n)
      (H.filtered.differential_preserves_spectralBoundaries 0 a n)).baseChange ℂ)
    (FilteredRationalCochainComplex.quotientDirectHodgeStep (H.filtered.hodge n)
      (H.filtered.spectralCycles 0 a n) (H.filtered.spectralBoundaries 0 a n) p)
    (FilteredRationalCochainComplex.quotientDirectHodgeStep (H.filtered.hodge (n+1))
      (H.filtered.spectralCycles 0 (a-(0:ℕ)) (n+1))
      (H.filtered.spectralBoundaries 0 (a-(0:ℕ)) (n+1)) p)
  exact quotientStrict_of_subspace_eq (H.filtered.hodge n) (H.filtered.hodge (n+1))
    ((H.filtered.weight n).step a) ((H.filtered.weight n).step (a-1))
    ((H.filtered.weight (n+1)).step a) ((H.filtered.weight (n+1)).step (a-1))
    _ _ _ _ (H.filtered.spectralCycles_zero a n) (H.filtered.spectralBoundaries_zero a n)
    (by simp) (by simp)
    (H.filtered.complex.d n (n+1)).hom
    (fun x hx => H.filtered.weight_preserves n (n+1) a ⟨x,hx,rfl⟩)
    (fun x hx => H.filtered.weight_preserves n (n+1) (a-1) ⟨x,hx,rfl⟩)
    _ _ p (H.graded_strict_differential a n p)

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge
