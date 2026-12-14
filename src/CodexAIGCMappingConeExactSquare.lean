import CodexAIGCFiniteFilteredAcyclic
import CodexAIGCAcyclicMappingConeCriterion
import Mathlib.Algebra.Category.ModuleCat.Biproducts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
namespace CodexAIGC.MappingConeExactSquare
variable {R : Type} [CommRing R]
  {A B C D : CochainComplex (ModuleCat.{0} R) ℤ}
  (f : A ⟶ B) (g : C ⟶ D) (a : A ⟶ C) (b : B ⟶ D) (h : f ≫ b = a ≫ g)

def degreeIso (n : ℤ) : (mappingCone f).X n ≅ A.X (n+1) ⊞ B.X n :=
  homotopyCofiber.XIsoBiprod f n (n+1) rfl

theorem inrX_eq (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
    homotopyCofiber.inrX f i = biprod.inr ≫ (homotopyCofiber.XIsoBiprod f i j hij).inv := by
  obtain rfl := (ComplexShape.up ℤ).next_eq' hij
  simp only [homotopyCofiber.inrX,dif_pos hij]

theorem map_degree (n : ℤ) :
    (mappingCone.map f g a b h).f n ≫ (degreeIso g n).hom =
      (degreeIso f n).hom ≫ biprod.map (a.f (n+1)) (b.f n) := by
  apply mappingCone.ext_from f (n+1) n rfl
  · simp only [Category.assoc,mappingCone.map,mappingCone.inl_v_desc_f_assoc,
      HomComplex.Cochain.zero_cochain_comp_v,HomComplex.Cochain.ofHom_v]
    simp [degreeIso,
      mappingCone.inl,homotopyCofiber.inlX,Category.assoc]
  · simp only [Category.assoc,mappingCone.map,mappingCone.inr_f_desc_f_assoc,
      HomologicalComplex.comp_f]
    change b.f n ≫ homotopyCofiber.inrX g n ≫ (degreeIso g n).hom =
      homotopyCofiber.inrX f n ≫ (degreeIso f n).hom ≫ biprod.map (a.f (n+1)) (b.f n)
    rw [inrX_eq g n (n+1) rfl,inrX_eq f n (n+1) rfl]
    simp only [degreeIso,Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,
      Category.comp_id,biprod.inr_map]

theorem map_degree_formula (n : ℤ) :
    (mappingCone.map f g a b h).f n =
      (degreeIso f n).hom ≫ biprod.map (a.f (n+1)) (b.f n) ≫ (degreeIso g n).inv := by
  have H := congrArg (fun t => t ≫ (degreeIso g n).inv) (map_degree f g a b h n)
  simpa only [Category.assoc,Iso.hom_inv_id,Category.comp_id] using H

theorem map_mono [Mono a] [Mono b] : Mono (mappingCone.map f g a b h) := by
  apply mono_of_mono_f
  intro n
  rw [map_degree_formula]
  infer_instance

theorem map_epi [Epi a] [Epi b] : Epi (mappingCone.map f g a b h) := by
  apply epi_of_epi_f
  intro n
  rw [map_degree_formula]
  infer_instance

end CodexAIGC.MappingConeExactSquare
