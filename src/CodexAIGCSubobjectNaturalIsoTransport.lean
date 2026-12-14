import CodexAIGCExactFunctorSubobjectMap

/-! Actual: selected subobjects commute with genuine natural
isomorphisms of mono-preserving functors, using the actual inclusion square. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.ExactFunctorFiltrations
open CategoryTheory
variable {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} [F.PreservesMonomorphisms] [G.PreservesMonomorphisms]

omit [F.PreservesMonomorphisms] [G.PreservesMonomorphisms] in
lemma mappedSubobject_naturalIso_arrow (e : F ≅ G) {A : C} (P : Subobject A) :
    F.map P.arrow ≫ (e.app A).hom = (e.app (P : C)).hom ≫ G.map P.arrow :=
  e.hom.naturality P.arrow

lemma mappedSubobject_naturalIso_transport (e : F ≅ G) {A : C} (P : Subobject A) :
    (Subobject.map (e.app A).hom).obj (mappedSubobject F P) =
      mappedSubobject G P := by
  change (Subobject.map (e.app A).hom).obj (Subobject.mk (F.map P.arrow)) =
    Subobject.mk (G.map P.arrow)
  rw [Subobject.map_mk]
  exact Subobject.mk_eq_mk_of_comm _ _ (e.app (P : C))
    (mappedSubobject_naturalIso_arrow e P).symm

end CodexAIGC.MixedHodge.ExactFunctorFiltrations