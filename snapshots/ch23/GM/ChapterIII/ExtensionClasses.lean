/- Actual extension triples and their middle-map equivalence, III.5 Exercise 2(a). -/
module
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
@[expose] public section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
universe v u
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
namespace GM.ChapterIII.ExtensionClasses
variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A literal short exact triple with fixed endpoints. Its middle object ranges
through all objects of A, so no skeleton or smallness assertion is hidden. -/
structure Extension (X Y : A) where
  middle : A
  i : Y ⟶ middle
  p : middle ⟶ X
  zero : i ≫ p = 0
  exact : (ShortComplex.mk i p zero).ShortExact

namespace Extension
variable {X Y : A}
abbrev sequence (E : Extension X Y) : ShortComplex A := ShortComplex.mk E.i E.p E.zero
instance (E : Extension X Y) : Mono E.i := E.exact.mono_f
instance (E : Extension X Y) : Epi E.p := E.exact.epi_g

/-- The middle arrow in the printed diagram, with the endpoint identities
expressed as the two actual commutative squares. -/
structure Map (E F : Extension X Y) where
  middle : E.middle ⟶ F.middle
  left : E.i ≫ middle = F.i
  right : middle ≫ F.p = E.p

def Map.shortComplex {E F : Extension X Y} (f : E.Map F) : E.sequence ⟶ F.sequence where
  τ₁ := 𝟙 Y
  τ₂ := f.middle
  τ₃ := 𝟙 X
  comm₁₂ := by simpa using f.left.symm
  comm₂₃ := by simpa using f.right

instance Map.isIso {E F : Extension X Y} (f : E.Map F) : IsIso f.middle := by
  let φ := f.shortComplex
  have : IsIso φ.τ₁ := by dsimp [φ,Map.shortComplex]; infer_instance
  have : IsIso φ.τ₃ := by dsimp [φ,Map.shortComplex]; infer_instance
  exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ E.exact F.exact

def Map.id (E : Extension X Y) : E.Map E := ⟨𝟙 _, by simp, by simp⟩
def Map.comp {E F G : Extension X Y} (f : E.Map F) (g : F.Map G) : E.Map G :=
  ⟨f.middle ≫ g.middle, by rw [← assoc,f.left,g.left], by rw [assoc,g.right,f.right]⟩
def Map.inv {E F : Extension X Y} (f : E.Map F) : F.Map E :=
  ⟨CategoryTheory.inv f.middle,
    by rw [← f.left,assoc,IsIso.hom_inv_id,comp_id],
    by rw [← f.right,← assoc,IsIso.inv_hom_id,id_comp]⟩

/-- Exactly the relation in the original exercise, not equality of Ext classes. -/
def Equivalent (E F : Extension X Y) : Prop := Nonempty (E.Map F)
theorem equivalent_refl (E : Extension X Y) : E.Equivalent E := ⟨Map.id E⟩
theorem equivalent_symm {E F : Extension X Y} (h : E.Equivalent F) : F.Equivalent E :=
  h.elim (fun f => ⟨f.inv⟩)
theorem equivalent_trans {E F G : Extension X Y}
    (h : E.Equivalent F) (k : F.Equivalent G) : E.Equivalent G :=
  h.elim (fun f => k.elim (fun g => ⟨f.comp g⟩))
instance setoid (X Y : A) : Setoid (Extension X Y) where
  r := Equivalent
  iseqv := ⟨equivalent_refl, equivalent_symm, equivalent_trans⟩
end Extension

/-- The actual quotient is in Type (max u v); a later comparison proves its
smallness relative to the book's chosen derived Hom universe. -/
def Classes (X Y : A) : Type (max u v) := Quotient (Extension.setoid X Y)
def classOf {X Y : A} (E : Extension X Y) : Classes X Y := Quotient.mk _ E
@[simp] theorem classOf_eq_iff {X Y : A} (E F : Extension X Y) :
    classOf E = classOf F ↔ E.Equivalent F := Quotient.eq
end GM.ChapterIII.ExtensionClasses
