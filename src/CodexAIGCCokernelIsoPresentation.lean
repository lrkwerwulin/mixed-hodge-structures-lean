import Mathlib.CategoryTheory.Limits.Shapes.Kernels

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.CokernelIsoPresentation
variable {A : Type*} [Category A] [HasZeroMorphisms A]

def presentation {X Y H Y' H' : A} (f : X ⟶ Y) (p : Y ⟶ H) (w : f ≫ p = 0)
    (hp : IsColimit (CokernelCofork.ofπ p w)) (e : Y ≅ Y') (u : H ≅ H')
    (f' : X ⟶ Y') (hf : f ≫ e.hom = f')
    (w' : f' ≫ (e.inv ≫ p ≫ u.hom) = 0) :
    IsColimit (CokernelCofork.ofπ (e.inv ≫ p ≫ u.hom) w') := by
  let h₀ := CokernelCofork.isColimitOfIsColimitOfIff hp f' e.symm (by
    intro W φ
    rw [← hf]
    simp only [Iso.symm_hom,Category.assoc,Iso.hom_inv_id_assoc])
  exact IsColimit.ofIsoColimit h₀ (Cofork.ext u (by
    simp only [CokernelCofork.π_ofπ,Category.assoc,Iso.symm_hom]))

end CodexAIGC.CokernelIsoPresentation
