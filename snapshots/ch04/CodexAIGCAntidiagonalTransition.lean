import Mathlib.Algebra.Homology.HomologicalComplex

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.AntidiagonalTransition
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable (T : ℕ → ℕ → C) (d : ∀ a q,T (a+1) q ⟶ T a (q+1))
  (t : ∀ a q,T a q ⟶ T (a+1) q)

omit [HasZeroMorphisms C] in
theorem comm_cast (comm : ∀ a q,t (a+1) q ≫ d (a+1) q = d a q ≫ t a (q+1))
    (n a b q : ℕ) (hn : n=a+1) (hb : n=b) :
    t n q ≫ eqToHom (congrArg (fun k => T (k+1) q) hb) ≫ d b q =
      eqToHom (congrArg (fun k => T k q) hn) ≫ d a q ≫ t a (q+1) ≫
        eqToHom (congrArg (fun k => T k (q+1)) (hn.symm.trans hb)) := by
  subst b n
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id,comm]

theorem boundary_cast (boundary : ∀ q,t 0 q ≫ d 0 q = 0)
    (n b q : ℕ) (hn : n=0) (hb : b=0) :
    t n q ≫ eqToHom (congrArg (fun k => T (k+1) q) (hn.trans hb.symm)) ≫ d b q = 0 := by
  subst n b
  simp only [eqToHom_refl,Category.id_comp,boundary]

variable (p : ℕ) (K L : CochainComplex C ℕ)
  (eK : ∀ (q : ℕ) (_hq : q ≤ p),K.X q ≅ T (p-q) q)
  (eL : ∀ (q : ℕ) (_hq : q ≤ p+1),L.X q ≅ T (p+1-q) q)

def component (q : ℕ) : K.X q ⟶ L.X q :=
  if hq : q ≤ p then
    (eK q hq).hom ≫ t (p-q) q ≫
      eqToHom (congrArg (fun n => T n q) (by omega : p-q+1=(p+1)-q)) ≫
        (eL q (by omega)).inv
  else 0

@[reassoc] theorem component_formula (q : ℕ) (hq : q ≤ p) :
    (eK q hq).inv ≫ component T t p K L eK eL q =
      t (p-q) q ≫ eqToHom (congrArg (fun n => T n q) (by omega : p-q+1=(p+1)-q)) ≫
        (eL q (by omega)).inv := by
  simp only [component,dif_pos hq,Iso.inv_hom_id_assoc]

variable (hK : ∀ q (hq : q < p),(eK q (by omega)).inv ≫ K.d q (q+1) =
  eqToHom (congrArg (fun n => T n q) (by omega : p-q=p-(q+1)+1)) ≫
    d (p-(q+1)) q ≫ (eK (q+1) (by omega)).inv)
  (hL : ∀ q (hq : q < p+1),(eL q (by omega)).inv ≫ L.d q (q+1) =
  eqToHom (congrArg (fun n => T n q) (by omega : p+1-q=(p+1)-(q+1)+1)) ≫
    d ((p+1)-(q+1)) q ≫ (eL (q+1) (by omega)).inv)

include hL in
theorem component_d (q : ℕ) (hq : q ≤ p) :
    (eK q hq).inv ≫ component T t p K L eK eL q ≫ L.d q (q+1) =
      t (p-q) q ≫
        eqToHom (congrArg (fun n => T n q) (by omega : p-q+1=((p+1)-(q+1))+1)) ≫
          d ((p+1)-(q+1)) q ≫ (eL (q+1) (by omega)).inv := by
  rw [component_formula_assoc,hL q (by omega)]
  simp only [eqToHom_trans_assoc]

include hK in
theorem d_component (q : ℕ) (hq : q < p) :
    (eK q (by omega)).inv ≫ K.d q (q+1) ≫ component T t p K L eK eL (q+1) =
      eqToHom (congrArg (fun n => T n q) (by omega : p-q=p-(q+1)+1)) ≫
        d (p-(q+1)) q ≫ t (p-(q+1)) (q+1) ≫
          eqToHom (congrArg (fun n => T n (q+1))
            (by omega : p-(q+1)+1=(p+1)-(q+1))) ≫ (eL (q+1) (by omega)).inv := by
  rw [← Category.assoc (eK q (by omega)).inv,hK q hq]
  simp only [Category.assoc,component_formula T t p K L eK eL (q+1) (by omega)]

include hK hL in
theorem comm_lt (comm : ∀ a q,t (a+1) q ≫ d (a+1) q = d a q ≫ t a (q+1))
    (q : ℕ) (hq : q < p) :
    component T t p K L eK eL q ≫ L.d q (q+1) =
      K.d q (q+1) ≫ component T t p K L eK eL (q+1) := by
  apply (cancel_epi (eK q (by omega)).inv).mp
  rw [component_d T d t p K L eK eL hL q (by omega),d_component T d t p K L eK eL hK q hq]
  have h := comm_cast T d t comm (p-q) (p-(q+1)) ((p+1)-(q+1)) q (by omega) (by omega)
  simpa only [Category.assoc] using congrArg (fun f => f ≫ (eL (q+1) (by omega)).inv) h

include hL in
theorem comm_top (boundary : ∀ q,t 0 q ≫ d 0 q = 0) :
    component T t p K L eK eL p ≫ L.d p (p+1) =
      K.d p (p+1) ≫ component T t p K L eK eL (p+1) := by
  apply (cancel_epi (eK p le_rfl).inv).mp
  have hz : component T t p K L eK eL (p+1) = 0 :=
    dif_neg (by omega : ¬p+1 ≤ p)
  rw [component_d T d t p K L eK eL hL p le_rfl,hz,comp_zero,comp_zero]
  have h := boundary_cast T d t boundary (p-p) ((p+1)-(p+1)) p (by omega) (by omega)
  simpa only [Category.assoc,zero_comp] using congrArg (fun f => f ≫ (eL (p+1) le_rfl).inv) h

include hK hL in
theorem comm_all (comm : ∀ a q,t (a+1) q ≫ d (a+1) q = d a q ≫ t a (q+1))
    (boundary : ∀ q,t 0 q ≫ d 0 q = 0) (q : ℕ) :
    component T t p K L eK eL q ≫ L.d q (q+1) =
      K.d q (q+1) ≫ component T t p K L eK eL (q+1) := by
  by_cases hq : q < p
  · exact comm_lt T d t p K L eK eL hK hL comm q hq
  by_cases he : q=p
  · subst q
    exact comm_top T d t p K L eK eL hL boundary
  · simp only [component,dif_neg (show ¬q ≤ p by omega),
      dif_neg (show ¬q+1 ≤ p by omega),zero_comp,comp_zero]

def map (comm : ∀ a q,t (a+1) q ≫ d (a+1) q = d a q ≫ t a (q+1))
    (boundary : ∀ q,t 0 q ≫ d 0 q = 0) : K ⟶ L :=
  CochainComplex.ofHom (component T t p K L eK eL) (comm_all T d t p K L eK eL hK hL comm boundary)

end CodexAIGC.AntidiagonalTransition
