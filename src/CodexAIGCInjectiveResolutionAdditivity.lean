import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.AcyclicResolution
open CategoryTheory CategoryTheory.Limits
universe u
variable (A : Type u) [Category A] [Abelian A] [HasInjectiveResolutions A]

lemma injectiveResolutions_map_add {S T : A} (f g : S ⟶ T) :
    (injectiveResolutions A).map (f+g) =
      (injectiveResolutions A).map f + (injectiveResolutions A).map g := by
  change (HomotopyCategory.quotient A (.up ℕ)).map
      (InjectiveResolution.desc (f+g) _ _) =
    (HomotopyCategory.quotient A (.up ℕ)).map (InjectiveResolution.desc f _ _) +
      (HomotopyCategory.quotient A (.up ℕ)).map (InjectiveResolution.desc g _ _)
  rw [← Functor.map_add]
  apply HomotopyCategory.eq_of_homotopy
  apply InjectiveResolution.descHomotopy (f+g)
  · exact InjectiveResolution.desc_commutes (f+g) _ _
  · simp only [Preadditive.comp_add, InjectiveResolution.desc_commutes,
      Functor.map_add, Preadditive.add_comp]

end CodexAIGC.MixedHodge.AcyclicResolution
