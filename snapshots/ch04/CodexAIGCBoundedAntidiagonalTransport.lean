import CodexAIGCBoundedAntidiagonalComplex

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.BoundedAntidiagonalComplex
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
variable (T : ℕ → ℕ → C) (d : ∀ a q,T (a+1) q ⟶ T a (q+1))

theorem inv_d (sq : ∀ a q,d (a+1) q ≫ d a (q+1) = 0) (p q : ℕ) (hq : q < p) :
    (termIso T d sq p q (by omega)).inv ≫ (complex T d sq p).d q (q+1) =
      eqToHom (congrArg (fun a => T a q) (by omega : p-q = (p-(q+1))+1)) ≫
        d (p-(q+1)) q ≫ (termIso T d sq p (q+1) (by omega)).inv := by
  dsimp only [complex]
  rw [CochainComplex.of_d]
  rw [differential,dif_pos hq]
  have h0 : T (p-q) q = term T p q := by
    simp only [term,if_pos (show q ≤ p by omega)]
  have h1 : term T p q = T (p-(q+1)+1) q := by
    simp only [term,if_pos (show q ≤ p by omega)]
    congr 1
    omega
  have h2 : T (p-(q+1)) (q+1) = term T p (q+1) := by
    simp only [term,if_pos (show q+1 ≤ p by omega)]
  change eqToHom h0 ≫ (eqToHom h1 ≫ d (p-(q+1)) q ≫ eqToHom h2) =
    eqToHom (h0.trans h1) ≫ d (p-(q+1)) q ≫ eqToHom h2
  exact eqToHom_trans_assoc h0 h1 _

end CodexAIGC.BoundedAntidiagonalComplex
