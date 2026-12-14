import CodexAIGCSmoothSubdivisionPreservesSmallChains
import CodexAIGCSmallSmoothSingularRelativeComplex
import CodexAIGCChainCokernelHomotopyDescent

/-! Actual subdivision and local-center homotopy descend to the native
relative complex because their preservation of the small-chain range is
proved. No quotient compatibility or acyclicity is assumed here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory Limits HomologicalComplex Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular

lemma module_range_preservation_annihilates
    {R : Type} [CommRing R] {A B C D Z : ModuleCat R}
    (i : A ⟶ B) (j : C ⟶ D) (f : B ⟶ D) (π : D ⟶ Z)
    (hj : j ≫ π = 0)
    (hf : ∀ x ∈ LinearMap.range i.hom, f x ∈ LinearMap.range j.hom) :
    i ≫ f ≫ π = 0 := by
  ext x
  obtain ⟨y,hy⟩ := hf (i x) ⟨x,rfl⟩
  have hz := ConcreteCategory.congr_hom hj y
  change π (j y) = 0 at hz
  change π (f (i x)) = 0
  rw [← hy]
  exact hz

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {J : Type} (U : J → Opens M)

lemma smallSmoothSingularSubdivision_projection_zero :
    smallSmoothSingularChainInclusion (M := M) I U ≫ smoothSingularSubdivision I ≫
      smallSmoothSingularRelativeProjection I U = 0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (smallSmoothSingularChainInclusion I U).f n ≫
    smoothSingularSubdivisionComponent I n ≫
      (smallSmoothSingularRelativeProjection I U).f n = 0
  apply module_range_preservation_annihilates
    ((smallSmoothSingularChainInclusion I U).f n)
    ((smallSmoothSingularChainInclusion I U).f n)
    (smoothSingularSubdivisionComponent I n)
    ((smallSmoothSingularRelativeProjection I U).f n)
  · exact congrArg (fun f => f.f n) (smallSmoothSingularRelativeProjection_comp I U)
  · exact smoothSingularSubdivision_preserves_smallRange (M := M) (I := I) (U := U) n

lemma smallSmoothSingularHomotopy_projection_zero (p q : ℕ) :
    (smallSmoothSingularChainInclusion (M := M) I U).f p ≫
      (smoothSingularSubdivisionHomotopy I).hom p q ≫
        (smallSmoothSingularRelativeProjection I U).f q = 0 := by
  by_cases hq : q = p+1
  · subst q
    simp only [smoothSingularSubdivisionHomotopy, Pi.single_eq_same]
    apply module_range_preservation_annihilates
      ((smallSmoothSingularChainInclusion I U).f p)
      ((smallSmoothSingularChainInclusion I U).f (p+1))
      (smoothSingularSubdivisionHomotopyComponent I p)
      ((smallSmoothSingularRelativeProjection I U).f (p+1))
    · exact congrArg (fun f => f.f (p+1)) (smallSmoothSingularRelativeProjection_comp I U)
    · exact smoothSingularSubdivisionHomotopy_preserves_smallRange
        (M := M) (I := I) (U := U) p
  · have hh : (smoothSingularSubdivisionHomotopy (M := M) I).hom p q = 0 :=
      (smoothSingularSubdivisionHomotopy I).zero p q (by simpa using Ne.symm hq)
    rw [hh]
    simp only [zero_comp, comp_zero]

/-- The actual relative subdivision, through the native cokernel. -/
def smallSmoothSingularRelativeSubdivision :
    smallSmoothSingularRelativeComplex (M := M) I U ⟶
      smallSmoothSingularRelativeComplex (M := M) I U :=
  ChainCokernelDescent.endDesc (smallSmoothSingularChainInclusion I U)
    (smoothSingularSubdivision I) (smallSmoothSingularSubdivision_projection_zero I U)

lemma smallSmoothSingularRelativeSubdivision_fac :
    smallSmoothSingularRelativeProjection (M := M) I U ≫
      smallSmoothSingularRelativeSubdivision I U =
        smoothSingularSubdivision I ≫ smallSmoothSingularRelativeProjection I U :=
  ChainCokernelDescent.endDesc_fac _ _ _

/-- Descending the identity through the cokernel really gives the identity. -/
lemma smallSmoothSingularRelative_identity_desc :
    ChainCokernelDescent.endDesc (smallSmoothSingularChainInclusion (M := M) I U)
      (𝟙 _) (by simpa only [Category.id_comp, Category.comp_id] using
        cokernel.condition (smallSmoothSingularChainInclusion I U)) =
      𝟙 (smallSmoothSingularRelativeComplex I U) := by
  change ChainCokernelDescent.endDesc (smallSmoothSingularChainInclusion I U) (𝟙 _) _ =
    𝟙 (cokernel (smallSmoothSingularChainInclusion I U))
  apply (cancel_epi (cokernel.π (smallSmoothSingularChainInclusion I U))).mp
  rw [ChainCokernelDescent.endDesc_fac]
  simp only [Category.id_comp, Category.comp_id]

/-- A genuine Homotopy id relativeS, rather than an assumed quotient
homotopy square. -/
def smallSmoothSingularRelativeSubdivisionHomotopy :
    Homotopy (𝟙 (smallSmoothSingularRelativeComplex (M := M) I U))
      (smallSmoothSingularRelativeSubdivision I U) := by
  have h := ChainCokernelDescent.quotientHomotopy
    (smallSmoothSingularChainInclusion I U)
    (f := 𝟙 _) (g := smoothSingularSubdivision I)
    (by simpa only [Category.id_comp, Category.comp_id] using
      cokernel.condition (smallSmoothSingularChainInclusion I U))
    (smallSmoothSingularSubdivision_projection_zero I U)
    (smoothSingularSubdivisionHomotopy I)
    (smallSmoothSingularHomotopy_projection_zero I U)
  simpa only [smallSmoothSingularRelative_identity_desc,
    smallSmoothSingularRelativeSubdivision] using h

end CodexAIGC.MixedHodge.SmoothSingular


