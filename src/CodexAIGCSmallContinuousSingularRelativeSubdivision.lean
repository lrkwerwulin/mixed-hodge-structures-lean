import CodexAIGCSmallSmoothSingularRelativeSubdivision
import CodexAIGCContinuousSubdivisionPreservesSmallChains
import CodexAIGCSmallContinuousSingularChains
import CodexAIGCChainCokernelHomotopyDescent

/-! Actual subdivision and local-center homotopy descend to the native
relative complex because their preservation of the small-chain range is
proved. No quotient compatibility or acyclicity is assumed here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory Limits HomologicalComplex Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular

variable {M : Type} [TopologicalSpace M] {J : Type} (U : J → Opens M)

lemma smallContinuousSingularSubdivision_projection_zero :
    smallContinuousSingularChainInclusion (M := M) U ≫ continuousSingularSubdivision ≫
      smallContinuousSingularRelativeProjection U = 0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (smallContinuousSingularChainInclusion U).f n ≫
    continuousSingularSubdivisionComponent n ≫
      (smallContinuousSingularRelativeProjection U).f n = 0
  apply SmoothSingular.module_range_preservation_annihilates
    ((smallContinuousSingularChainInclusion U).f n)
    ((smallContinuousSingularChainInclusion U).f n)
    (continuousSingularSubdivisionComponent n)
    ((smallContinuousSingularRelativeProjection U).f n)
  · exact congrArg (fun f => f.f n) (smallContinuousSingularRelativeProjection_comp U)
  · exact continuousSingularSubdivision_preserves_smallRange (M := M) (U := U) n

lemma smallContinuousSingularHomotopy_projection_zero (p q : ℕ) :
    (smallContinuousSingularChainInclusion (M := M) U).f p ≫
      (continuousSingularSubdivisionHomotopy).hom p q ≫
        (smallContinuousSingularRelativeProjection U).f q = 0 := by
  by_cases hq : q = p+1
  · subst q
    simp only [continuousSingularSubdivisionHomotopy, Pi.single_eq_same]
    apply SmoothSingular.module_range_preservation_annihilates
      ((smallContinuousSingularChainInclusion U).f p)
      ((smallContinuousSingularChainInclusion U).f (p+1))
      (continuousSingularSubdivisionHomotopyComponent p)
      ((smallContinuousSingularRelativeProjection U).f (p+1))
    · exact congrArg (fun f => f.f (p+1)) (smallContinuousSingularRelativeProjection_comp U)
    · exact continuousSingularSubdivisionHomotopy_preserves_smallRange
        (M := M) (U := U) p
  · have hh : (continuousSingularSubdivisionHomotopy (M := M)).hom p q = 0 :=
      (continuousSingularSubdivisionHomotopy).zero p q (by simpa using Ne.symm hq)
    rw [hh]
    simp only [zero_comp, comp_zero]

/-- The actual relative subdivision, through the native cokernel. -/
def smallContinuousSingularRelativeSubdivision :
    smallContinuousSingularRelativeComplex (M := M) U ⟶
      smallContinuousSingularRelativeComplex (M := M) U :=
  ChainCokernelDescent.endDesc (smallContinuousSingularChainInclusion U)
    (continuousSingularSubdivision) (smallContinuousSingularSubdivision_projection_zero U)

lemma smallContinuousSingularRelativeSubdivision_fac :
    smallContinuousSingularRelativeProjection (M := M) U ≫
      smallContinuousSingularRelativeSubdivision U =
        continuousSingularSubdivision ≫ smallContinuousSingularRelativeProjection U :=
  ChainCokernelDescent.endDesc_fac _ _ _

/-- Descending the identity through the cokernel really gives the identity. -/
lemma smallContinuousSingularRelative_identity_desc :
    ChainCokernelDescent.endDesc (smallContinuousSingularChainInclusion (M := M) U)
      (𝟙 _) (by simpa only [Category.id_comp, Category.comp_id] using
        cokernel.condition (smallContinuousSingularChainInclusion U)) =
      𝟙 (smallContinuousSingularRelativeComplex U) := by
  change ChainCokernelDescent.endDesc (smallContinuousSingularChainInclusion U) (𝟙 _) _ =
    𝟙 (cokernel (smallContinuousSingularChainInclusion U))
  apply (cancel_epi (cokernel.π (smallContinuousSingularChainInclusion U))).mp
  rw [ChainCokernelDescent.endDesc_fac]
  simp only [Category.id_comp, Category.comp_id]

/-- A genuine Homotopy id relativeS, rather than an assumed quotient
homotopy square. -/
def smallContinuousSingularRelativeSubdivisionHomotopy :
    Homotopy (𝟙 (smallContinuousSingularRelativeComplex (M := M) U))
      (smallContinuousSingularRelativeSubdivision U) := by
  have h := ChainCokernelDescent.quotientHomotopy
    (smallContinuousSingularChainInclusion U)
    (f := 𝟙 _) (g := continuousSingularSubdivision)
    (by simpa only [Category.id_comp, Category.comp_id] using
      cokernel.condition (smallContinuousSingularChainInclusion U))
    (smallContinuousSingularSubdivision_projection_zero U)
    (continuousSingularSubdivisionHomotopy)
    (smallContinuousSingularHomotopy_projection_zero U)
  simpa only [smallContinuousSingularRelative_identity_desc,
    smallContinuousSingularRelativeSubdivision] using h

end CodexAIGC.MixedHodge.ContinuousSingular





