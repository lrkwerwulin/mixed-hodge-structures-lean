import CodexAIGCStrictBifilteredExtensionBounds
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! The source rational extension criterion for raw monotone filtrations.
Finite dimension of the middle vector space and both filtration bounds are
conclusions of exactness and simultaneous strictness, not inputs. -/
noncomputable section
namespace CodexAIGC.MixedHodge
open Complexification CodexAIGC.FilteredLinearMap
variable {V U T : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U]
  [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T]

theorem raw_mixed_extension_filtration_bounds
    (H : MixedHodgeStructure V) (H'' : MixedHodgeStructure T)
    (W : ℤ → Submodule ℚ U) (F : ℤ → Submodule ℂ (Carrier U))
    (f : V →ₗ[ℚ] U) (g : U →ₗ[ℚ] T) (he : Function.Exact f g)
    (hfB : ∀ p n, Strict (f.baseChange ℂ)
      (H.hodge.step p ⊓ H.weight.complexify.step n) (F p ⊓ (W n).baseChange ℂ))
    (hgB : ∀ p n, Strict (g.baseChange ℂ)
      (F p ⊓ (W n).baseChange ℂ) (H''.hodge.step p ⊓ H''.weight.complexify.step n)) :
    (∃ a b : ℤ, W a = ⊥ ∧ W b = ⊤) ∧
    (∃ a b : ℤ, F a = ⊤ ∧ F b = ⊥) := by
  obtain ⟨⟨a,b,ha,hb⟩,hF⟩ := strict_bifiltered_extension_bounded
    (f.baseChange ℂ) (g.baseChange ℂ) (complexification_exact f g he)
    H.weight.complexify H''.weight.complexify H.hodge H''.hodge
    (fun n => (W n).baseChange ℂ) F hfB hgB
  refine ⟨⟨a,b,?_,?_⟩,hF⟩
  · apply Submodule.baseChange_injective (A := ℂ)
    simpa only [Submodule.baseChange_bot] using ha
  · apply Submodule.baseChange_injective (A := ℂ)
    simpa only [Submodule.baseChange_top] using hb

/-- The author's corrected Criterion 3.10 with no middle finite-dimensional
or bounded-filtration hypotheses. The given raw filtrations are preserved
exactly by the constructed middle Hodge structure. -/
theorem raw_mixed_extension_criterion
    (H : MixedHodgeStructure V) (H'' : MixedHodgeStructure T)
    (W : ℤ → Submodule ℚ U) (F : ℤ → Submodule ℂ (Carrier U))
    (hW : Monotone W) (hF : Antitone F)
    (f : V →ₗ[ℚ] U) (g : U →ₗ[ℚ] T)
    (he : Function.Exact f g) (hi : Function.Injective f) (hs : Function.Surjective g)
    (hfW : ∀ n, (H.weight.step n).map f ≤ W n)
    (hgW : ∀ n, (W n).map g ≤ H''.weight.step n)
    (hfF : ∀ p x, x ∈ H.hodge.step p → (f.baseChange ℂ) x ∈ F p)
    (hgF : ∀ p x, x ∈ F p → (g.baseChange ℂ) x ∈ H''.hodge.step p) :
    letI : FiniteDimensional ℚ U := exactMiddleFinite f g he
    (∃ middle : MixedHodgeStructure U,
      (∀ n, middle.weight.step n = W n) ∧ (∀ p, middle.hodge.step p = F p)) ↔
    ((∀ p n, Strict (f.baseChange ℂ)
      (H.hodge.step p ⊓ H.weight.complexify.step n) (F p ⊓ (W n).baseChange ℂ)) ∧
     (∀ p n, Strict (g.baseChange ℂ)
      (F p ⊓ (W n).baseChange ℂ) (H''.hodge.step p ⊓ H''.weight.complexify.step n))) := by
  letI : FiniteDimensional ℚ U := exactMiddleFinite f g he
  constructor
  · rintro ⟨middle,hMW,hMF⟩
    let left : MixedHodgeMorphism H middle :=
      ⟨f,by simpa only [hMW] using hfW,by
        intro p y hy
        obtain ⟨x,hx,rfl⟩ := hy
        rw [hMF]
        exact hfF p x hx⟩
    let right : MixedHodgeMorphism middle H'' :=
      ⟨g,by simpa only [hMW] using hgW,by
        intro p y hy
        obtain ⟨x,hx,rfl⟩ := hy
        rw [hMF] at hx
        exact hgF p x hx⟩
    exact ⟨by simpa only [IncreasingFiltration.complexify_step,hMF,hMW]
                using left.strict_bifiltered_step,
           by simpa only [IncreasingFiltration.complexify_step,hMF,hMW]
                using right.strict_bifiltered_step⟩
  · rintro ⟨hfB,hgB⟩
    obtain ⟨hWB,hFB⟩ := raw_mixed_extension_filtration_bounds H H'' W F f g he hfB hgB
    let WB : IncreasingFiltration ℚ U := ⟨W,hW,hWB⟩
    let FB : DecreasingFiltration ℂ (Carrier U) := ⟨F,hF,hFB⟩
    let middle := mixedExtensionOfBifiltered H H'' WB FB f g he hi hs hfB hgB
    exact ⟨middle,fun _ => rfl,fun _ => rfl⟩

end CodexAIGC.MixedHodge
