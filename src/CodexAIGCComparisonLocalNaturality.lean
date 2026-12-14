import CodexAIGCComparisonFunctorTransport

noncomputable section
universe u v u' v'
namespace CodexAIGC.MixedHodge.Comparison.Chain
open CategoryTheory
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {W : MorphismProperty C}

def AllObjects (P : C → Prop) : {s : Shape} → {X Y : C} → Chain W s X Y → Prop
  | _,_,_,.nil X => P X
  | _,X,_,.forward _ _ tail => P X ∧ tail.AllObjects P
  | _,X,_,.backward _ _ tail => P X ∧ tail.AllObjects P

theorem allObjects_source {P : C → Prop} {s : Shape} {X Y : C}
    (c : Chain W s X Y) (h : c.AllObjects P) : P X := by
  cases c with
  | nil => exact h
  | forward => exact h.1
  | backward => exact h.1

theorem allObjects_target {P : C → Prop} {s : Shape} {X Y : C}
    (c : Chain W s X Y) (h : c.AllObjects P) : P Y := by
  induction c with
  | nil => exact h
  | forward f hf tail ih => exact ih h.2
  | backward f hf tail ih => exact ih h.2

theorem toIso_local_naturality {F G : C ⥤ D} (P : C → Prop)
    (τ : ∀ X, P X → (F.obj X ⟶ G.obj X))
    (hn : ∀ {X Y} (f : X ⟶ Y) (hX : P X) (hY : P Y),
      F.map f ≫ τ Y hY = τ X hX ≫ G.map f)
    (hF : W.IsInvertedBy F) (hG : W.IsInvertedBy G)
    {s : Shape} {X Y : C} (c : Chain W s X Y) (hc : c.AllObjects P) :
    τ X (c.allObjects_source hc) ≫ (c.toIso G hG).hom =
      (c.toIso F hF).hom ≫ τ Y (c.allObjects_target hc) := by
  revert hc
  induction c with
  | nil X => intro hc; simp [toIso]
  | @forward s X M Y f hf tail ih =>
    intro hc
    letI : IsIso (F.map f) := hF f hf
    letI : IsIso (G.map f) := hG f hf
    change τ X hc.1 ≫ (G.map f ≫ (tail.toIso G hG).hom) =
      (F.map f ≫ (tail.toIso F hF).hom) ≫ τ Y _
    rw [← Category.assoc,← hn f hc.1 (tail.allObjects_source hc.2),Category.assoc,ih hc.2]
    exact (Category.assoc _ _ _).symm
  | @backward s X M Y f hf tail ih =>
    intro hc
    letI : IsIso (F.map f) := hF f hf
    letI : IsIso (G.map f) := hG f hf
    have hinv : τ X hc.1 ≫ inv (G.map f) =
        inv (F.map f) ≫ τ M (tail.allObjects_source hc.2) := by
      apply (cancel_epi (F.map f)).mp
      calc
        _ = τ M (tail.allObjects_source hc.2) := by
          rw [← Category.assoc,hn f (tail.allObjects_source hc.2) hc.1]
          simp [Category.assoc]
        _ = _ := by simp
    change τ X hc.1 ≫ (inv (G.map f) ≫ (tail.toIso G hG).hom) =
      (inv (F.map f) ≫ (tail.toIso F hF).hom) ≫ τ Y _
    rw [← Category.assoc,hinv,Category.assoc,ih hc.2]
    exact (Category.assoc _ _ _).symm

end CodexAIGC.MixedHodge.Comparison.Chain