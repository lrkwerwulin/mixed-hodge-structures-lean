import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! Restriction surjectivity survives forgetting module scalars. This
lemma concerns actual restriction maps, not derived acyclicity. -/
noncomputable section
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge
variable {R : Type} [Ring R] {X : TopCat}

theorem modulePresheaf_flasque_forget
    (F : TopCat.Presheaf (ModuleCat R) X)
    [TopCat.Presheaf.IsFlasque F] :
    TopCat.Presheaf.IsFlasque (F ⋙ forget₂ (ModuleCat R) AddCommGrpCat) := by
  constructor
  intro U V i
  apply (AddCommGrpCat.epi_iff_surjective _).2
  exact (ModuleCat.epi_iff_surjective (F.map i)).1 inferInstance

end CodexAIGC.MixedHodge
