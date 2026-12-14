import Mathlib.Algebra.Category.ModuleCat.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
namespace CodexAIGC.NormalizedLinearFunctor
variable {C : Type*} [Category C] {K : Type*} [Ring K]
universe u

def triple (F G H : C ⥤ Type u) : C ⥤ Type u where
  obj V := F.obj V × G.obj V × H.obj V
  map f := ↾fun x => (F.map f x.1,G.map f x.2.1,H.map f x.2.2)
  map_id V := by
    ext x
    · exact ConcreteCategory.congr_hom (F.map_id V) x.1
    · exact ConcreteCategory.congr_hom (G.map_id V) x.2.1
    · exact ConcreteCategory.congr_hom (H.map_id V) x.2.2
  map_comp f g := by
    ext x
    · exact ConcreteCategory.congr_hom (F.map_comp f g) x.1
    · exact ConcreteCategory.congr_hom (G.map_comp f g) x.2.1
    · exact ConcreteCategory.congr_hom (H.map_comp f g) x.2.2

def functor (Q : C → ModuleCat K) (S : C ⥤ Type*)
    (generators : ∀ V, S.obj V → Q V)
    (maps : ∀ {V W : C}, (V ⟶ W) → (Q V →ₗ[K] Q W))
    (h_map : ∀ {V W : C} (f : V ⟶ W) (i : S.obj V),
      maps f (generators V i) = generators W (S.map f i))
    (h_ext : ∀ (V W : C) (u v : Q V →ₗ[K] Q W),
      (∀ i : S.obj V, u (generators V i) = v (generators V i)) → u = v) : C ⥤ ModuleCat K where
  obj := Q
  map f := ModuleCat.ofHom (maps f)
  map_id V := by
    apply ModuleCat.hom_ext
    apply h_ext V V
    intro i
    change maps (𝟙 V) (generators V i) = generators V i
    rw [h_map,S.map_id]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply h_ext
    intro i
    change maps (f ≫ g) (generators _ i) = maps g (maps f (generators _ i))
    rw [h_map,h_map,h_map,S.map_comp]
    rfl

end CodexAIGC.NormalizedLinearFunctor
