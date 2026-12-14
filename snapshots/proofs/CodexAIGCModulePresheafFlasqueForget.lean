import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! Restriction surjectivity survives forgetting module scalars. This
lemma concerns actual restriction maps, not derived acyclicity. -/
noncomputable section
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge
universe u v w
variable {R : Type u} [Ring R] {X : TopCat.{v}}

theorem modulePresheaf_flasque_forget
    (F : TopCat.Presheaf (ModuleCat.{w} R) X)
    [TopCat.Presheaf.IsFlasque F] :
    TopCat.Presheaf.IsFlasque (F ⋙ forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}) := by
  constructor
  intro U V i
  apply (AddCommGrpCat.epi_iff_surjective _).2
  exact (ModuleCat.epi_iff_surjective (F.map i)).1 inferInstance

end CodexAIGC.MixedHodge
