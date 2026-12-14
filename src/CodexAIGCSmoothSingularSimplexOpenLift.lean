import CodexAIGCSmoothSingularSmoothMaps

/-! A simplex whose entire image lies in an open set has a genuine smooth
neighborhood extension into that open submanifold. -/
noncomputable section
open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace Opposite Set
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

def ExtendedSimplex.openLift {n : ℕ} (s : ExtendedSimplex (M := M) I n)
    (U : Opens M) (h : ∀ x, s.continuousSimplex I x ∈ U) :
    ExtendedSimplex (M := U) I n := by
  let B : Set s.neighborhood := s.extension ⁻¹' (U : Set M)
  have hB : IsOpen B := U.isOpen.preimage s.smooth.continuous
  let N : Opens (Fin (n+1) → ℝ) :=
    ⟨Subtype.val '' B, s.neighborhood.isOpen.isOpenMap_subtype_val _ hB⟩
  have hN : N ≤ s.neighborhood := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := hz
    exact y.2
  have hNU : ∀ z : N, s.extension (Opens.inclusion hN z) ∈ U := by
    intro z
    obtain ⟨y, hy, he⟩ := z.2
    have hyz : y = Opens.inclusion hN z := Subtype.ext he
    exact hyz ▸ hy
  refine ⟨N, ?_, fun z => ⟨s.extension (Opens.inclusion hN z), hNU z⟩, ?_⟩
  · intro x
    exact ⟨⟨x, s.contains x⟩, h x, rfl⟩
  · apply (ContMDiff.subtypeVal_comp_iff U _).mp
    exact s.smooth.comp (contMDiff_inclusion hN)

lemma ExtendedSimplex.openLift_continuousSimplex {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) (U : Opens M)
    (h : ∀ x, s.continuousSimplex I x ∈ U) (x : stdSimplex ℝ (Fin (n+1))) :
    (s.openLift U h).continuousSimplex I x = ⟨s.continuousSimplex I x, h x⟩ := by
  apply Subtype.ext
  rfl

end CodexAIGC.MixedHodge.SmoothSingular
