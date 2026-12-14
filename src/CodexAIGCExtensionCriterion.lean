import CodexAIGCMixedExtension

/-! The corrected rational extension criterion, including both directions. -/
noncomputable section

namespace CodexAIGC.MixedHodge

open Complexification CodexAIGC.FilteredLinearMap

variable {V U T : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T]

/-- Peters--Steenbrink 3.10 with the author's correction: simultaneous strictness is required. -/
theorem mixed_extension_criterion
    (H : MixedHodgeStructure V) (H'' : MixedHodgeStructure T)
    (W : IncreasingFiltration ℚ U) (F : DecreasingFiltration ℂ (Carrier U))
    (f : V →ₗ[ℚ] U) (g : U →ₗ[ℚ] T)
    (he : Function.Exact f g) (hi : Function.Injective f) (hs : Function.Surjective g)
    (hfW : ∀ n, (H.weight.step n).map f ≤ W.step n)
    (hgW : ∀ n, (W.step n).map g ≤ H''.weight.step n)
    (hfF : H.hodge.Preserves F (f.baseChange ℂ))
    (hgF : F.Preserves H''.hodge (g.baseChange ℂ)) :
    (∀ n, IsPure n (inducedGradedHodge W F n)) ↔
      ((∀ p n, Strict (f.baseChange ℂ)
        (H.hodge.step p ⊓ H.weight.complexify.step n) (F.step p ⊓ W.complexify.step n)) ∧
       (∀ p n, Strict (g.baseChange ℂ)
        (F.step p ⊓ W.complexify.step n) (H''.hodge.step p ⊓ H''.weight.complexify.step n))) := by
  constructor
  · intro hp
    let middle : MixedHodgeStructure U := ⟨W, F, hp⟩
    let left : MixedHodgeMorphism H middle := ⟨f, hfW, hfF⟩
    let right : MixedHodgeMorphism middle H'' := ⟨g, hgW, hgF⟩
    exact ⟨left.strict_bifiltered_step, right.strict_bifiltered_step⟩
  · rintro ⟨hfB, hgB⟩
    exact mixedExtension_isPure_of_bifiltered H H'' W F f g he hi hs hfB hgB

end CodexAIGC.MixedHodge
