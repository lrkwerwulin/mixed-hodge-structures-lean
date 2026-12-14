import CodexAIGCGradedQuotient

/-!
# Top-weight kernel mechanism behind Peters–Steenbrink 5.41–5.43

This is an actual proved linear-algebra lemma, not a newly
introduced axiom and not a statement about freely chosen Hodge
filtrations. If the whole source lives in W_k, the target has
W_(k-1)=0, and the induced map on the true quotient W_k/W_(k-1)
is injective, then the kernel of the ORIGINAL map is exactly
W_(k-1).

This lemma is the formal algebraic core of Corollaries 5.42–5.43;
the remaining geometric work is to prove top-weight injectivity
for the canonical Deligne MHS, rather than choosing arbitrary MHS.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge

variable {V W : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

/-- Exact linear-algebra statement behind the top-weight-kernel
corollaries, using actual graded quotients and their actual
induced linear map. -/
theorem kernel_eq_previous_weight_of_graded_injective
    (P Q : Submodule ℚ V) (P' Q' : Submodule ℚ W)
    (f : V →ₗ[ℚ] W)
    (hP : P = ⊤) (hQ' : Q' = ⊥)
    (hfP : ∀ x : V, x ∈ P → f x ∈ P')
    (hfQ : ∀ x : V, x ∈ Q → f x ∈ Q')
    (hi : Function.Injective (gradedMap P Q P' Q' f hfP hfQ)) :
    LinearMap.ker f = Q := by
  apply le_antisymm
  · intro x hx
    have hxP : x ∈ P := by rw [hP]; trivial
    let z : P := ⟨x, hxP⟩
    have he : gradedMap P Q P' Q' f hfP hfQ
        (gradedClass P Q z) = 0 := by
      rw [gradedMap_class]
      have hfzero : numeratorMap P P' f hfP z = 0 := by
        apply Subtype.ext
        exact LinearMap.mem_ker.mp hx
      rw [hfzero]
      exact map_zero (gradedClass P' Q')
    have he0 : gradedClass P Q z = 0 := by
      apply hi
      simpa only [map_zero] using he
    have hz : z ∈ relativeSubspace P Q := by
      rw [← (relativeSubspace P Q).ker_mkQ]
      exact LinearMap.mem_ker.mpr he0
    exact hz
  · intro x hx
    have hfx : f x ∈ Q' := hfQ x hx
    rw [hQ'] at hfx
    exact LinearMap.mem_ker.mpr (by simpa using hfx)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
