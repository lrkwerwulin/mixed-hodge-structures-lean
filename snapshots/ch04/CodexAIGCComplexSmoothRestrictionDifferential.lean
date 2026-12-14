import CodexAIGCComplexSmoothOpenRestriction
import Mathlib.CategoryTheory.Whiskering

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace CodexAIGC.ComplexSmoothRestrictionDifferential

open MixedHodge.ManifoldDifferentialForms

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

/-- The actual restriction isomorphism for smooth forms respects exterior differentiation. -/
theorem comm (U : Opens M) (p : ℕ) :
    Functor.whiskerLeft ((Opens.isOpenEmbedding (X := TopCat.of M) U).functor.op)
      (ComplexSmoothPresheafResolution.differential (M := M) I p) ≫
      (ComplexSmoothOpenRestriction.presheafIso I U (p+1)).hom =
    (ComplexSmoothOpenRestriction.presheafIso I U p).hom ≫
      ComplexSmoothPresheafResolution.differential (M := U) I p := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  exact (complexExteriorDerivativeLinear_comp_pullbackLinear I I p _ _).symm

#print axioms comm

end CodexAIGC.ComplexSmoothRestrictionDifferential
