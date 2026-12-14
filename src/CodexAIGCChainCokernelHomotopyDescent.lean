import CodexAIGCChainCokernelDegreeDescent
import Mathlib.Algebra.Homology.Homotopy

/-! A genuine native homotopy whose components annihilate the included
subcomplex modulo the quotient descends to the actual cokernel complex.
The compatibility inputs express subcomplex preservation, not acyclicity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.ChainCokernelDescent
variable {R : Type} [CommRing R] {A C : ChainComplex (ModuleCat.{0} R) ℕ}
  (i : A ⟶ C) {f g : C ⟶ C}
  (hf : i ≫ f ≫ cokernel.π i = 0) (hg : i ≫ g ≫ cokernel.π i = 0)
  (H : Homotopy f g)
  (hH : ∀ p q, i.f p ≫ H.hom p q ≫ (cokernel.π i).f q = 0)

def quotientHomotopyComponent (p q : ℕ) : (cokernel i).X p ⟶ (cokernel i).X q :=
  degreeDesc i p q (H.hom p q ≫ (cokernel.π i).f q) (hH p q)

lemma quotientHomotopyComponent_fac (p q : ℕ) :
    (cokernel.π i).f p ≫ quotientHomotopyComponent i H hH p q =
      H.hom p q ≫ (cokernel.π i).f q :=
  degreeDesc_fac _ _ _ _ _

def quotientHomotopy : Homotopy (endDesc i f hf) (endDesc i g hg) where
  hom := quotientHomotopyComponent i H hH
  zero p q hpq := by
    apply (cancel_epi ((cokernel.π i).f p)).mp
    rw [quotientHomotopyComponent_fac, H.zero p q hpq]
    simp only [zero_comp, comp_zero]
  comm n := by
    apply (cancel_epi ((cokernel.π i).f n)).mp
    rw [endDesc_fac_degree]
    have he := congrArg (fun t => t ≫ (cokernel.π i).f n) (H.comm n)
    have h₁ := congrArg
      (fun t => t ≫ quotientHomotopyComponent i H hH ((ComplexShape.down ℕ).next n) n)
      ((cokernel.π i).comm n ((ComplexShape.down ℕ).next n))
    have h₂ := congrArg
      (fun t => H.hom n ((ComplexShape.down ℕ).prev n) ≫ t)
      ((cokernel.π i).comm ((ComplexShape.down ℕ).prev n) n)
    simp only [Category.assoc, quotientHomotopyComponent_fac] at h₁
    have h₃ := congrArg
      (fun t => t ≫ (cokernel i).d ((ComplexShape.down ℕ).prev n) n)
      (quotientHomotopyComponent_fac i H hH n ((ComplexShape.down ℕ).prev n))
    simp only [Category.assoc] at h₃
    simp only [dNext, prevD, AddMonoidHom.mk'_apply,
      Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
      endDesc_fac_degree] at he ⊢
    rw [h₁, h₃, h₂]
    exact he
end CodexAIGC.MixedHodge.ChainCokernelDescent
