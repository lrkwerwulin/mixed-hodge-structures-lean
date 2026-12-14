import CodexAIGCOpenCoverLocallyFiniteShrinking

/-! Relative shrinking and finite labels inside a prescribed open domain. -/
noncomputable section
open Set TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {M J : Type} [TopologicalSpace M]

def openInside (A U : Opens M) : Opens A :=
  ⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtype_val⟩

def openImage (A : Opens M) (W : Opens A) : Opens M :=
  ⟨Subtype.val '' (W : Set A), A.isOpen.isOpenMap_subtype_val _ W.isOpen⟩

lemma openImage_le (A : Opens M) (W : Opens A) : openImage A W ≤ A := by
  rintro x ⟨y, _, rfl⟩
  exact y.property

lemma openImage_mem (A : Opens M) (W : Opens A) (x : A) :
    (x : M) ∈ openImage A W ↔ x ∈ W := by
  constructor
  · rintro ⟨y, hy, he⟩
    have : y = x := Subtype.ext he
    simpa [this] using hy
  · intro hx
    exact ⟨x, hx, rfl⟩

lemma relativeCover_shrink (A : Opens M) [ParacompactSpace A] [NormalSpace A]
    (U : J → Opens M) (hc : ∀ x : A, ∃ j, (x : M) ∈ U j) :
    ∃ V : J → Opens A, (∀ x : A, ∃ j, x ∈ V j) ∧
      LocallyFinite (fun j => (V j : Set A)) ∧
      ∀ j, closure (V j : Set A) ⊆ openInside A (U j) :=
  openCover_locallyFinite_closure_shrink (fun j => openInside A (U j)) hc

end CodexAIGC.MixedHodge.SmoothSingular
