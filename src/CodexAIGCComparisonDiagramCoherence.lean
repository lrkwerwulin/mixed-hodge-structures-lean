import CodexAIGCComparisonDiagramComposition

/-! Coherence of actual diagram compositions. Only square/shape proofs are
proof-irrelevant; the intermediate arrows and tail diagrams are retained.
Prepared source: not yet compiled. -/
noncomputable section
universe u v
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
variable {C : Type u} [Category.{v} C] {W : MorphismProperty C}
namespace Chain

 theorem Hom.id_comp {s : Shape} {X Y X' Y' : C}
    {c : Chain W s X Y} {d : Chain W s X' Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (h : Hom W c d a b) : HEq ((Hom.id c).comp h) h := by
  induction h with
  | nil a => simp only [Hom.id,Hom.comp]; congr! 1; exact Category.id_comp _
  | forward square rest ih =>
    simp only [Hom.id,Hom.comp]
    congr! 1 <;> first | exact ih | simp only [Category.id_comp]
  | backward square rest ih =>
    simp only [Hom.id,Hom.comp]
    congr! 1 <;> first | exact ih | simp only [Category.id_comp]

 theorem Hom.comp_id {s : Shape} {X Y X' Y' : C}
    {c : Chain W s X Y} {d : Chain W s X' Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (h : Hom W c d a b) : HEq (h.comp (Hom.id d)) h := by
  induction h with
  | nil a => simp only [Hom.id,Hom.comp]; congr! 1; exact Category.comp_id _
  | forward square rest ih =>
    simp only [Hom.id,Hom.comp]
    congr! 1 <;> first | exact ih | simp only [Category.comp_id]
  | backward square rest ih =>
    simp only [Hom.id,Hom.comp]
    congr! 1 <;> first | exact ih | simp only [Category.comp_id]

 theorem Hom.comp_assoc {s : Shape} {X₀ Y₀ X₁ Y₁ X₂ Y₂ X₃ Y₃ : C}
    {c₀ : Chain W s X₀ Y₀} {c₁ : Chain W s X₁ Y₁}
    {c₂ : Chain W s X₂ Y₂} {c₃ : Chain W s X₃ Y₃}
    {a₀ : X₀ ⟶ X₁} {b₀ : Y₀ ⟶ Y₁} {a₁ : X₁ ⟶ X₂} {b₁ : Y₁ ⟶ Y₂}
    {a₂ : X₂ ⟶ X₃} {b₂ : Y₂ ⟶ Y₃}
    (h : Hom W c₀ c₁ a₀ b₀) (g : Hom W c₁ c₂ a₁ b₁) (k : Hom W c₂ c₃ a₂ b₂) :
    HEq ((h.comp g).comp k) (h.comp (g.comp k)) := by
  induction s generalizing X₀ Y₀ X₁ Y₁ X₂ Y₂ X₃ Y₃ with
  | nil =>
    cases h; cases g; cases k
    simp only [Hom.comp]
    congr! 1
    exact Category.assoc _ _ _
  | forward s ih =>
    cases h with
    | forward hs ht =>
      cases g with
      | forward gs gt =>
        cases k with
        | forward ks kt =>
          have ha := ih ht gt kt
          simp only [Hom.comp]
          congr! 1 <;> first | exact ha | simp only [Category.assoc]
  | backward s ih =>
    cases h with
    | backward hs ht =>
      cases g with
      | backward gs gt =>
        cases k with
        | backward ks kt =>
          have ha := ih ht gt kt
          simp only [Hom.comp]
          congr! 1 <;> first | exact ha | simp only [Category.assoc]
theorem Hom.id_castShape {s t : Shape} {X Y : C} (c : Chain W s X Y) (e : s=t) :
    (Hom.id c).castShape e = Hom.id (c.castShape e) := by
  cases e
  rfl

theorem Hom.castShape_trans {s t r : Shape} {X Y X' Y' : C}
    {c : Chain W s X Y} {d : Chain W s X' Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (h : Hom W c d a b) (e : s=t) (f : t=r) :
    HEq ((h.castShape e).castShape f) (h.castShape (e.trans f)) := by
  cases e
  cases f
  rfl

theorem Hom.comp_castShape {s t : Shape} {X Y X' Y' X'' Y'' : C}
    {c : Chain W s X Y} {d : Chain W s X' Y'} {e : Chain W s X'' Y''}
    {a : X ⟶ X'} {b : Y ⟶ Y'} {a' : X' ⟶ X''} {b' : Y' ⟶ Y''}
    (h : Hom W c d a b) (g : Hom W d e a' b') (eq : s=t) :
    (h.comp g).castShape eq = (h.castShape eq).comp (g.castShape eq) := by
  cases eq
  rfl
end Chain
namespace PseudoMorphism

@[ext] theorem Hom.ext {X Y X' Y' : C}
    {p : PseudoMorphism W X Y} {q : PseudoMorphism W X' Y'}
    {h g : Hom p q} (hs : h.source=g.source) (ht : h.target=g.target)
    (hi : h.intermediate=g.intermediate) (hc : HEq h.tail g.tail) : h=g := by
  cases h
  cases g
  dsimp at hs ht hi hc
  cases hs
  cases ht
  cases hi
  cases hc
  rfl
theorem Hom.id_comp {X Y X' Y' : C}
    {p : PseudoMorphism W X Y} {q : PseudoMorphism W X' Y'} (h : Hom p q) :
    (Hom.id p).comp h = h := by
  apply Hom.ext
  · exact Category.id_comp _
  · exact Category.id_comp _
  · exact Category.id_comp _
  · change HEq (((Chain.Hom.id p.tail).castShape h.shape_eq).comp h.tail) h.tail
    rw [Chain.Hom.id_castShape]
    exact Chain.Hom.id_comp h.tail

theorem Hom.comp_id {X Y X' Y' : C}
    {p : PseudoMorphism W X Y} {q : PseudoMorphism W X' Y'} (h : Hom p q) :
    h.comp (Hom.id q) = h := by
  apply Hom.ext
  · exact Category.comp_id _
  · exact Category.comp_id _
  · exact Category.comp_id _
  · change HEq (h.tail.comp (Chain.Hom.id q.tail)) h.tail
    exact Chain.Hom.comp_id h.tail

theorem Hom.comp_assoc {X₀ Y₀ X₁ Y₁ X₂ Y₂ X₃ Y₃ : C}
    {p₀ : PseudoMorphism W X₀ Y₀} {p₁ : PseudoMorphism W X₁ Y₁}
    {p₂ : PseudoMorphism W X₂ Y₂} {p₃ : PseudoMorphism W X₃ Y₃}
    (h : Hom p₀ p₁) (g : Hom p₁ p₂) (k : Hom p₂ p₃) :
    (h.comp g).comp k = h.comp (g.comp k) := by
  rcases p₀ with ⟨I₀,a₀,s₀,c₀⟩
  rcases p₁ with ⟨I₁,a₁,s₁,c₁⟩
  rcases p₂ with ⟨I₂,a₂,s₂,c₂⟩
  rcases p₃ with ⟨I₃,a₃,s₃,c₃⟩
  rcases h with ⟨u₀,v₀,w₀,e₀,h₀,t₀⟩
  rcases g with ⟨u₁,v₁,w₁,e₁,h₁,t₁⟩
  rcases k with ⟨u₂,v₂,w₂,e₂,h₂,t₂⟩
  dsimp at e₀ e₁ e₂
  cases e₀
  cases e₁
  cases e₂
  apply Hom.ext
  · exact Category.assoc _ _ _
  · exact Category.assoc _ _ _
  · exact Category.assoc _ _ _
  · exact Chain.Hom.comp_assoc t₀ t₁ t₂
end PseudoMorphism
end CodexAIGC.MixedHodge.Comparison