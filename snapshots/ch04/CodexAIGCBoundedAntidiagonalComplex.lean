import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject
namespace CodexAIGC.BoundedAntidiagonalComplex
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
variable (T : ℕ → ℕ → C) (d : ∀ a q,T (a+1) q ⟶ T a (q+1))

def term (p q : ℕ) : C := if q ≤ p then T (p-q) q else 0

def differential (p q : ℕ) : term T p q ⟶ term T p (q+1) :=
  if h : q < p then
    eqToHom (by
      simp only [term,if_pos (show q ≤ p by omega)]
      congr 1
      omega) ≫ d (p-(q+1)) q ≫
    eqToHom (by simp only [term,if_pos (show q+1 ≤ p by omega)])
  else 0

omit [HasZeroObject C] in
@[reassoc] theorem square_cast
    (sq : ∀ a q,d (a+1) q ≫ d a (q+1) = 0) (a b q : ℕ) (h : a=b+1) :
    d a q ≫ eqToHom (congrArg (fun n => T n (q+1)) h) ≫ d b (q+1) = 0 := by
  subst a
  simp only [eqToHom_refl,Category.id_comp,sq]

theorem differential_sq
    (sq : ∀ a q,d (a+1) q ≫ d a (q+1) = 0) (p q : ℕ) :
    differential T d p q ≫ differential T d p (q+1) = 0 := by
  by_cases h : q+1 < p
  · have hq : q < p := by omega
    have ha : p-(q+1) = (p-((q+1)+1))+1 := by omega
    simp only [differential,dif_pos h,dif_pos hq,Category.assoc,
      eqToHom_trans_assoc]
    rw [square_cast_assoc T d sq _ _ _ ha,zero_comp,comp_zero]
  · simp only [differential,dif_neg h,comp_zero]

def complex (sq : ∀ a q,d (a+1) q ≫ d a (q+1) = 0) (p : ℕ) :
    CochainComplex C ℕ :=
  CochainComplex.of (term T p) (differential T d p) (differential_sq T d sq p)

def termIso (sq : ∀ a q,d (a+1) q ≫ d a (q+1) = 0) (p q : ℕ) (hq : q ≤ p) :
    (complex T d sq p).X q ≅ T (p-q) q :=
  eqToIso (by change term T p q = _;simp only [term,if_pos hq])

theorem above (sq : ∀ a q,d (a+1) q ≫ d a (q+1) = 0) (p q : ℕ) (hq : p < q) :
    IsZero ((complex T d sq p).X q) := by
  change IsZero (term T p q)
  simpa only [term,if_neg (show ¬q ≤ p by omega)] using isZero_zero C

end CodexAIGC.BoundedAntidiagonalComplex
