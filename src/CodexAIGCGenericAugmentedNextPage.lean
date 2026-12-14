import CodexAIGCGenericSpectralAugmentedComponents
import CodexAIGCCoefficientShortAugmentationHomology

/-! Prepared and unverified: the actual next-page augmentation obtained
by taking genuine homology of the scalar-augmented adjacent short complex.
Agreement with the raw κ representative-defined next-page comparison is a
separate coherence theorem, not an assumed field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S] (f : K →+* S) (hf : f.Flat)
  {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain S}
  (b : Comparison.PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict f D))

def homologicalNextPageAugmentation (t : ℕ) (a n : ℤ) :
    letI := extendScalars_preservesHomology f hf
    (ModuleCat.extendScalars f).obj
      (ModuleCat.of K (C.weighted.SpectralPage ((t+1)+1) a n)) ⟶
        ModuleCat.of S (D.weighted.SpectralPage ((t+1)+1) a n) := by
  letI := extendScalars_preservesHomology f hf
  exact (ModuleCat.extendScalars f).map (C.weighted.nextPageHomologyIso (t+1) a n).hom ≫
    ((C.weighted.pageShortComplex (t+1) a n).mapHomologyIso
      (ModuleCat.extendScalars f)).inv ≫
      ShortComplex.homologyMap (augmentedSpectralShortComparison f b t a n) ≫
        (D.weighted.nextPageHomologyIso (t+1) a n).inv

theorem augmentedSpectralShortComparison_isIso (t : ℕ)
    (h : ∀ a n : ℤ, IsIso (augmentedSpectralPageComparison f b t a n))
    (a n : ℤ) : IsIso (augmentedSpectralShortComparison f b t a n) := by
  have h₁ : IsIso (augmentedSpectralShortComparison f b t a n).τ₁ := by
    rw [augmentedSpectralShortComparison_left]
    exact h _ _
  have h₂ : IsIso (augmentedSpectralShortComparison f b t a n).τ₂ := by
    rw [augmentedSpectralShortComparison_middle]
    exact h _ _
  have h₃ : IsIso (augmentedSpectralShortComparison f b t a n).τ₃ := by
    rw [augmentedSpectralShortComparison_right]
    exact h _ _
  letI := h₁
  letI := h₂
  letI := h₃
  exact ShortComplex.isIso_of_isIso _

theorem homologicalNextPageAugmentation_isIso (t : ℕ)
    (h : ∀ a n : ℤ, IsIso (augmentedSpectralPageComparison f b t a n))
    (a n : ℤ) :
    letI := extendScalars_preservesHomology f hf
    IsIso (homologicalNextPageAugmentation f hf b t a n) := by
  letI := extendScalars_preservesHomology f hf
  letI := augmentedSpectralShortComparison_isIso f b t h a n
  unfold homologicalNextPageAugmentation
  infer_instance

end CodexAIGC.MixedHodge.BoundedWeightedCochain