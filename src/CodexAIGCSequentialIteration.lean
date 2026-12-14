import Mathlib.CategoryTheory.Functor.OfSequence

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace CodexAIGC.SequentialIteration
variable {C : Type*} [Category C] {X : ℕ → C}
  (f : ∀ n, X n ⟶ X (n+1))
  (I : ∀ p n, X p ⟶ X (p+n))
  (h₀ : ∀ p, I p 0 = 𝟙 _)
  (h₁ : ∀ p n, I p (n+1) = I p n ≫ f (p+n))
include f h₀ h₁

theorem iterate_eq (p n : ℕ) :
    I p n = (Functor.ofSequence f).map (homOfLE (Nat.le_add_right p n)) := by
  induction n with
  | zero =>
    exact (h₀ p).trans (((Functor.ofSequence f).map_id p).symm.trans
      (congrArg (Functor.ofSequence f).map (Subsingleton.elim _ _)))
  | succ n ih =>
    rw [h₁, ih]
    have he := ((Functor.ofSequence f).map_comp
      (homOfLE (Nat.le_add_right p n)) (homOfLE (Nat.le_add_right (p+n) 1))).symm
    rw [Functor.ofSequence_map_homOfLE_succ] at he
    exact he.trans (congrArg (Functor.ofSequence f).map (Subsingleton.elim _ _))

theorem cast_eq (p q : ℕ) (h : p ≤ q) :
    I p (q-p) ≫ eqToHom (congrArg X (Nat.add_sub_of_le h)) =
      (Functor.ofSequence f).map (homOfLE h) := by
  rw [iterate_eq f I h₀ h₁]
  have he := ((Functor.ofSequence f).map_comp
    (homOfLE (Nat.le_add_right p (q-p))) (eqToHom (Nat.add_sub_of_le h))).symm
  rw [eqToHom_map] at he
  exact he.trans (congrArg (Functor.ofSequence f).map (Subsingleton.elim _ _))

theorem map_id (p : ℕ) :
    I p (p-p) ≫ eqToHom (congrArg X (Nat.add_sub_of_le (le_refl p))) = 𝟙 _ := by
  rw [cast_eq f I h₀ h₁]
  exact (congrArg (Functor.ofSequence f).map
    (Subsingleton.elim (homOfLE (le_refl p)) (𝟙 p))).trans
    ((Functor.ofSequence f).map_id p)

theorem map_comp (p q r : ℕ) (h : p ≤ q) (k : q ≤ r) :
    I p (r-p) ≫ eqToHom (congrArg X (Nat.add_sub_of_le (le_trans h k))) =
      (I p (q-p) ≫ eqToHom (congrArg X (Nat.add_sub_of_le h))) ≫
      (I q (r-q) ≫ eqToHom (congrArg X (Nat.add_sub_of_le k))) := by
  calc
    _ = (Functor.ofSequence f).map (homOfLE (le_trans h k)) :=
      cast_eq f I h₀ h₁ p r (le_trans h k)
    _ = (Functor.ofSequence f).map (homOfLE h) ≫
        (Functor.ofSequence f).map (homOfLE k) :=
      (congrArg (Functor.ofSequence f).map
        (Subsingleton.elim (homOfLE (le_trans h k)) (homOfLE h ≫ homOfLE k))).trans
          ((Functor.ofSequence f).map_comp (homOfLE h) (homOfLE k))
    _ = _ := congrArg₂ (fun a b => a ≫ b)
      (cast_eq f I h₀ h₁ p q h).symm (cast_eq f I h₀ h₁ q r k).symm

end CodexAIGC.SequentialIteration
