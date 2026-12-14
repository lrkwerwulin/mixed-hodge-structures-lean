import CodexAIGCExactFunctorSubobjectMap

/-! Selected subobject representatives of a composite functor and of
successive functors define the same actual subobject. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.ExactFunctorFiltrations
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  (F : C ⥤ D) (G : D ⥤ E)
  [F.PreservesMonomorphisms] [G.PreservesMonomorphisms]

theorem mappedSubobject_comp {A : C} (P : Subobject A) :
    mappedSubobject G (mappedSubobject F P) = mappedSubobject (F ⋙ G) P := by
  apply Subobject.mk_eq_mk_of_comm _ _ (G.mapIso (mappedSubobjectIso F P))
  change G.map (mappedSubobjectIso F P).hom ≫ G.map (F.map P.arrow) =
    G.map (mappedSubobject F P).arrow
  rw [← G.map_comp,mappedSubobjectIso_hom_arrow]

end CodexAIGC.MixedHodge.ExactFunctorFiltrations
