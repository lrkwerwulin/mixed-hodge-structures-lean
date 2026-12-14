import CodexAIGCKoszulCohomologyNaturality
import CodexAIGCKoszulExponentialRaw

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace Opposite MonoidalCategory
open scoped TensorProduct

namespace CodexAIGC.KoszulCohomologyNaturality

variable {T : TopCat.{0}}

abbrev presheafTerm (P Q : T.Presheaf (ModuleCat ℚ)) (a q : ℕ) :
    T.Presheaf (ModuleCat ℚ) :=
  ModuleTensorStalk.tensorPresheaf (P ⋙ SymmetricPowerStalk.power a)
    (Q ⋙ ExteriorPowerStalk.power q)

theorem presheafTerm_map (P Q : T.Presheaf (ModuleCat ℚ)) (a q : ℕ)
    {U V : (Opens T)ᵒᵖ} (j : U ⟶ V) :
    ((presheafTerm P Q a q).map j).hom =
      TensorProduct.map (SymmetricPowerMap.map (ι := Fin a) (P.map j).hom)
        (exteriorPower.map q (Q.map j).hom) := by
  change (((SymmetricPowerStalk.power a).map (P.map j) ▷
    (ExteriorPowerStalk.power q).obj (Q.obj U)) ≫
      ((SymmetricPowerStalk.power a).obj (P.obj V) ◁
        (ExteriorPowerStalk.power q).map (Q.map j))).hom = _
  rw [← tensorHom_def]
  rfl

/-- The ordinary Koszul differential on the symmetric-exterior presheaf,
with the section maps specified by a morphism of module presheaves. -/
def presheafDifferential {P Q : T.Presheaf (ModuleCat ℚ)} (f : P ⟶ Q) (a q : ℕ) :
    presheafTerm P Q (a+1) q ⟶ presheafTerm P Q a (q+1) where
  app U := ModuleCat.ofHom (SymmetricExteriorDifferential.d (f.app U).hom a q)
  naturality := by
    intro U V j
    apply ModuleCat.hom_ext
    change (SymmetricExteriorDifferential.d (f.app V).hom a q).comp
      ((presheafTerm P Q (a+1) q).map j).hom =
      ((presheafTerm P Q a (q+1)).map j).hom.comp
        (SymmetricExteriorDifferential.d (f.app U).hom a q)
    rw [presheafTerm_map, presheafTerm_map]
    exact (SymmetricExteriorDifferential.d_naturality (f.app U).hom (f.app V).hom
      (P.map j).hom (Q.map j).hom (congrArg ModuleCat.Hom.hom (f.naturality j)).symm a q).symm

theorem presheafDifferential_sq {P Q : T.Presheaf (ModuleCat ℚ)} (f : P ⟶ Q) (a q : ℕ) :
    presheafDifferential f (a+1) q ≫ presheafDifferential f a (q+1) = 0 := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  exact SymmetricExteriorDifferential.d_comp_d (f.app U).hom a q

#print axioms presheafTerm_map
#print axioms presheafDifferential
#print axioms presheafDifferential_sq

end CodexAIGC.KoszulCohomologyNaturality

