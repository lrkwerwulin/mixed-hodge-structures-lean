import Mathlib.CategoryTheory.Limits.Shapes.Images
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Int.Cast.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.ColimitImageExhaustive
variable {A : Type*} [Category A] (F : ℕ ⥤ A) [HasColimit F] (W : ℤ ⥤ A)
  (p : W ⟶ (Functor.const ℤ).obj (colimit F)) [∀ m, Mono (p.app m)]
  (e : ∀ n : ℕ, F.obj n ⟶ W.obj (n : ℤ)) [∀ n, Epi (e n)]
  (h : ∀ n, e n ≫ p.app (n : ℤ) = colimit.ι F n)

include p h in
theorem natural {a b : ℕ} (f : a ⟶ b) :
    F.map f ≫ e b = e a ≫ W.map (homOfLE (show (a : ℤ) ≤ (b : ℤ) from by
      have hab := leOfHom f
      omega)) := by
  let u : (a : ℤ) ⟶ (b : ℤ) := homOfLE (by have hab := leOfHom f; omega)
  have hp : W.map u ≫ p.app (b : ℤ) = p.app (a : ℤ) := by
    simpa only [Functor.const,Category.comp_id] using p.naturality u
  apply (cancel_mono (p.app (b : ℤ))).mp
  change (F.map f ≫ e b) ≫ p.app (b : ℤ) = (e a ≫ W.map u) ≫ p.app (b : ℤ)
  rw [Category.assoc,h b,Category.assoc,hp,h a]
  exact colimit.w F f

def natCocone (S : Cocone W) : Cocone F where
  pt := S.pt
  ι := {
    app n := e n ≫ S.ι.app (n : ℤ)
    naturality := by
      intro a b f
      let u : (a : ℤ) ⟶ (b : ℤ) := homOfLE (by have hab := leOfHom f; omega)
      simp only [Functor.const,Category.comp_id]
      rw [← Category.assoc,natural F W p e h f,Category.assoc]
      exact congrArg (fun t => e a ≫ t) (S.w u) }

def isColimit : IsColimit (⟨colimit F,p⟩ : Cocone W) := by
  let d (S : Cocone W) := colimit.desc F (natCocone F W p e h S)
  have facNat (S : Cocone W) (n : ℕ) : p.app (n : ℤ) ≫ d S = S.ι.app (n : ℤ) := by
    apply (cancel_epi (e n)).mp
    rw [← Category.assoc,h n]
    exact colimit.ι_desc (natCocone F W p e h S) n
  refine { desc := d, fac := ?_, uniq := ?_ }
  · intro S j
    let u : j ⟶ (j.toNat : ℤ) := homOfLE (by omega)
    have hp : W.map u ≫ p.app (j.toNat : ℤ) = p.app j := by
      simpa only [Functor.const,Category.comp_id] using p.naturality u
    change p.app j ≫ d S = S.ι.app j
    calc
      _ = W.map u ≫ (p.app (j.toNat : ℤ) ≫ d S) := by rw [← Category.assoc,hp]
      _ = W.map u ≫ S.ι.app (j.toNat : ℤ) := by rw [facNat]
      _ = S.ι.app j := S.w u
  · intro S m hm
    apply colimit.hom_ext
    intro n
    calc
      colimit.ι F n ≫ m = e n ≫ S.ι.app (n : ℤ) := by
        rw [← h n,Category.assoc]
        exact congrArg (fun t => e n ≫ t) (hm (n : ℤ))
      _ = colimit.ι F n ≫ d S := (colimit.ι_desc (natCocone F W p e h S) n).symm

end CodexAIGC.ColimitImageExhaustive
