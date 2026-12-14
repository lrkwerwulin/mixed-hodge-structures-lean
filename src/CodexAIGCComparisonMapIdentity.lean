import CodexAIGCComparisonNaturalTransformations

/-! Prepared, unverified: identity mapping preserves the entire raw kappa
diagram. This is proved recursively, including every backwards tail. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
variable {C : Type u} [Category.{v} C] {W : MorphismProperty C}
namespace Chain

theorem map_identity {s : Shape} {X Y : C} (c : Chain W s X Y) :
    c.map (𝟭 C) W (fun _ hf => hf) = c := by
  induction c with
  | nil X => rfl
  | forward f hf tail ih => simpa only [map,Functor.id_obj,Functor.id_map] using congrArg (Chain.forward f hf) ih
  | backward f hf tail ih => simpa only [map,Functor.id_obj,Functor.id_map] using congrArg (Chain.backward f hf) ih
end Chain
namespace PseudoMorphism

theorem map_identity {X Y : C} (p : PseudoMorphism W X Y) :
    p.map (𝟭 C) (fun _ hf => hf) = p := by
  cases p
  simp only [map,Functor.id_obj,Functor.id_map,Chain.map_identity]

end PseudoMorphism
end CodexAIGC.MixedHodge.Comparison