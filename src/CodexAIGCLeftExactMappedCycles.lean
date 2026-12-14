import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! Prepared, unverified: a left exact functor maps a short complex to an
exact one when its actual boundary-to-cycles arrow maps to an epimorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.AcyclicResolution
open CategoryTheory CategoryTheory.Limits
universe u v
variable {A : Type u} [Category A] [Abelian A]
  {B : Type v} [Category B] [Abelian B]

lemma mapped_shortComplex_exact_of_epi_toCycles
    (G : A ⥤ B) [G.PreservesZeroMorphisms] [PreservesFiniteLimits G]
    (S : ShortComplex A) [Epi (G.map S.toCycles)] : (S.map G).Exact := by
  let e := G.mapIso S.cyclesIsoKernel ≪≫ PreservesKernel.iso G S.g
  have hh : G.map S.toCycles ≫ e.hom =
      kernel.lift (G.map S.g) (G.map S.f) (by rw [← G.map_comp, S.zero, G.map_zero]) := by
    rw [← cancel_mono (kernel.ι (G.map S.g))]
    dsimp [e]
    simp only [PreservesKernel.iso_hom,
      Category.assoc, kernelComparison_comp_ι, ← G.map_comp,
      kernel.lift_ι, ShortComplex.toCycles_i]
  apply (S.map G).exact_iff_epi_kernel_lift.mpr
  haveI : Epi (G.map S.toCycles ≫ e.hom) := inferInstance
  rw [hh] at this
  exact this

end CodexAIGC.MixedHodge.AcyclicResolution
