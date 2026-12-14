import CodexAIGCKoszulSectionTermIso

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.KoszulCohomologyNaturality

variable {T : TopCat.{0}} {P Q : T.Presheaf (ModuleCat ℚ)}

private abbrev boundaryIso (f : P ⟶ Q) (a q : ℕ) (U : (Opens T)ᵒᵖ) :
    (cokernel (presheafDifferential f a q)).obj U ≅ ModuleCat.of ℚ (BoundaryQuotient (f.app U).hom a q) :=
  sectionCokernelIso (presheafDifferential f a q) U

set_option maxHeartbeats 500000 in
theorem boundaryIso_restrict (f : P ⟶ Q) (a q : ℕ) {U V : (Opens T)ᵒᵖ} (j : U ⟶ V) :
    (cokernel (presheafDifferential f a q)).map j ≫ (boundaryIso f a q V).hom =
      (boundaryIso f a q U).hom ≫ ModuleCat.ofHom (boundaryQuotientMap
        (f.app U).hom (f.app V).hom (P.map j).hom (Q.map j).hom (restrictionSquare f j) a q) := by
  let δ := presheafDifferential f a q
  let L := boundaryQuotientMap (f.app U).hom (f.app V).hom
    (P.map j).hom (Q.map j).hom (restrictionSquare f j) a q
  let e := boundaryIso f a q U
  let g := boundaryIso f a q V
  change (cokernel δ).map j ≫ g.hom = e.hom ≫ ModuleCat.ofHom L
  apply (cancel_epi e.inv).mp
  rw [← Category.assoc e.inv e.hom, Iso.inv_hom_id, Category.id_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (SymmetricExteriorDifferential.d (f.app U).hom a q).range.mkQ_surjective x
  change g.hom ((cokernel δ).map j (e.inv ((δ.app U).hom.range.mkQ z))) =
    L ((δ.app U).hom.range.mkQ z)
  change (sectionCokernelIso δ V).hom
    ((cokernel δ).map j ((sectionCokernelIso δ U).inv ((δ.app U).hom.range.mkQ z))) = _
  rw [sectionCokernel_restrict]
  change (δ.app V).hom.range.mkQ (((presheafTerm P Q a (q+1)).map j).hom z) =
    (δ.app V).hom.range.mkQ (TensorProduct.map (SymmetricPowerMap.map (ι := Fin a) (P.map j).hom)
      (exteriorPower.map (q+1) (Q.map j).hom) z)
  rw [presheafTerm_map]
  rfl

set_option maxHeartbeats 500000 in
/-- The positive-degree class maps form a morphism of the actual module
presheaves, where the target is the categorical cokernel of the differential. -/
def presheafClass (f : P ⟶ Q) (a q : ℕ) :
    presheafTerm (kernel f) (cokernel f) a (q+1) ⟶ cokernel (presheafDifferential f a q) where
  app U := (sectionTermIso f a (q+1) U).hom ≫ ModuleCat.ofHom (classMap (f.app U).hom a q) ≫
    (boundaryIso f a q U).inv
  naturality := by
    intro U V j
    let e := sectionTermIso f a (q+1) U
    let g := boundaryIso f a q V
    apply (cancel_mono g.hom).mp
    change (((presheafTerm (kernel f) (cokernel f) a (q+1)).map j) ≫
        (sectionTermIso f a (q+1) V).hom ≫ ModuleCat.ofHom (classMap (f.app V).hom a q) ≫ g.inv) ≫
        g.hom =
      (e.hom ≫ ModuleCat.ofHom (classMap (f.app U).hom a q) ≫ (boundaryIso f a q U).inv) ≫
        (cokernel (presheafDifferential f a q)).map j ≫ g.hom
    rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ← Category.assoc, sectionTermIso_restrict f a q j]
    have hb : (boundaryIso f a q U).inv ≫ (cokernel (presheafDifferential f a q)).map j ≫
        g.hom = ModuleCat.ofHom (boundaryQuotientMap (f.app U).hom (f.app V).hom
          (P.map j).hom (Q.map j).hom (restrictionSquare f j) a q) := by
      change (boundaryIso f a q U).inv ≫ (cokernel (presheafDifferential f a q)).map j ≫
        (boundaryIso f a q V).hom = _
      rw [boundaryIso_restrict f a q j, Iso.inv_hom_id_assoc]
    simp only [Category.assoc, hb]
    exact congrArg (fun u => e.hom ≫ ModuleCat.ofHom u)
      (classMap_natural (f.app U).hom (f.app V).hom (P.map j).hom (Q.map j).hom
        (restrictionSquare f j) a q).symm

#print axioms boundaryIso_restrict
#print axioms presheafClass

end CodexAIGC.KoszulCohomologyNaturality

