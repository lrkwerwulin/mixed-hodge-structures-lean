import CodexAIGCPresheafCokernelExtendNat

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.PresheafExtendNatSectionNormalization

open CategoryTheory HomologicalComplex Opposite TopologicalSpace

variable {R : Type} [CommRing R] {T : TopCat.{0}}

abbrev P := (Opens T)ᵒᵖ ⥤ ModuleCat.{0} R
private abbrev E := ComplexShape.embeddingUpNat

/-- The actual extension component isomorphism, evaluated on sections. -/
def termIso (K : CochainComplex (P (R := R) (T := T)) ℕ)
    (p : ℕ) (U : Opens T) : ((K.extend E).X (p : ℤ)).obj (op U) ≅ (K.X p).obj (op U) :=
  ((evaluation (Opens T)ᵒᵖ (ModuleCat.{0} R)).obj (op U)).mapIso
    (K.extendXIso E rfl)

theorem d_value (K : CochainComplex (P (R := R) (T := T)) ℕ)
    (p q : ℕ) (U : Opens T) (a : ((K.extend E).X (p : ℤ)).obj (op U)) :
    (termIso K q U).hom (((K.extend E).d (p : ℤ) (q : ℤ)).app (op U) a) =
      (K.d p q).app (op U) ((termIso K p U).hom a) := by
  have he : (K.extend E).d (p : ℤ) (q : ℤ) ≫
      (K.extendXIso E (i' := (q : ℤ)) (rfl : E.f q = (q : ℤ))).hom =
      (K.extendXIso E (i' := (p : ℤ)) (rfl : E.f p = (p : ℤ))).hom ≫ K.d p q := by
    simp only [extend_d_eq K E (i' := (p : ℤ)) (j' := (q : ℤ))
      (rfl : E.f p = (p : ℤ)) (rfl : E.f q = (q : ℤ)),
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app he (op U)) a

theorem inclusion_value {A B : CochainComplex (P (R := R) (T := T)) ℕ} (i : A ⟶ B)
    (p : ℕ) (U : Opens T) (a : ((A.extend E).X (p : ℤ)).obj (op U)) :
    (termIso B p U).hom (((extendMap i E).f (p : ℤ)).app (op U) a) =
      (i.f p).app (op U) ((termIso A p U).hom a) := by
  have hi : (extendMap i E).f (p : ℤ) ≫
      (B.extendXIso E (i' := (p : ℤ)) (rfl : E.f p = (p : ℤ))).hom =
      (A.extendXIso E (i' := (p : ℤ)) (rfl : E.f p = (p : ℤ))).hom ≫ i.f p := by
    simp only [extendMap_f i E (i' := (p : ℤ)) (rfl : E.f p = (p : ℤ)),
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hi (op U)) a

theorem restrict_value (K : CochainComplex (P (R := R) (T := T)) ℕ) (p : ℕ)
    {V U : Opens T} (h : V ≤ U) (a : ((K.extend E).X (p : ℤ)).obj (op U)) :
    (termIso K p V).hom (((K.extend E).X (p : ℤ)).map (homOfLE h).op a) =
      (K.X p).map (homOfLE h).op ((termIso K p U).hom a) :=
  ConcreteCategory.congr_hom
    ((K.extendXIso E (rfl : E.f p = (p : ℤ))).hom.naturality (homOfLE h).op) a

theorem hom_inv_value {U V : ModuleCat.{0} R} (e : U ≅ V) (b : V) :
    e.hom (e.inv b) = b :=
  ConcreteCategory.congr_hom e.inv_hom_id b

end CodexAIGC.PresheafExtendNatSectionNormalization

#print axioms CodexAIGC.PresheafExtendNatSectionNormalization.d_value
#print axioms CodexAIGC.PresheafExtendNatSectionNormalization.inclusion_value
#print axioms CodexAIGC.PresheafExtendNatSectionNormalization.restrict_value
