import CodexAIGCPresheafCokernelLocalLift

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.PresheafCokernelExtendNat

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite TopologicalSpace

variable {R : Type} [CommRing R] {T : TopCat.{0}}

private abbrev P := (Opens T)ᵒᵖ ⥤ ModuleCat.{0} R
private abbrev E := ComplexShape.embeddingUpNat

private def termIso (K : CochainComplex (P (R := R) (T := T)) ℕ)
    (p : ℕ) (U : Opens T) : ((K.extend E).X (p : ℤ)).obj (op U) ≅ (K.X p).obj (op U) :=
  ((evaluation (Opens T)ᵒᵖ (ModuleCat.{0} R)).obj (op U)).mapIso
    (K.extendXIso E rfl)

private theorem d_value (K : CochainComplex (P (R := R) (T := T)) ℕ)
    (p q : ℕ) (U : Opens T) (a : ((K.extend E).X (p : ℤ)).obj (op U)) :
    (termIso K q U).hom (((K.extend E).d (p : ℤ) (q : ℤ)).app (op U) a) =
      (K.d p q).app (op U) ((termIso K p U).hom a) := by
  have he : (K.extend E).d (p : ℤ) (q : ℤ) ≫ (K.extendXIso E (rfl : E.f q = (q : ℤ))).hom =
      (K.extendXIso E (rfl : E.f p = (p : ℤ))).hom ≫ K.d p q := by
    have h : (K.extend E).d (p : ℤ) (q : ℤ) =
        (K.extendXIso E (rfl : E.f p = (p : ℤ))).hom ≫ K.d p q ≫
          (K.extendXIso E (rfl : E.f q = (q : ℤ))).inv :=
      extend_d_eq K E (rfl : E.f p = (p : ℤ)) (rfl : E.f q = (q : ℤ))
    rw [h,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app he (op U)) a

private theorem inclusion_value {A B : CochainComplex (P (R := R) (T := T)) ℕ} (i : A ⟶ B)
    (p : ℕ) (U : Opens T) (a : ((A.extend E).X (p : ℤ)).obj (op U)) :
    (termIso B p U).hom (((extendMap i E).f (p : ℤ)).app (op U) a) =
      (i.f p).app (op U) ((termIso A p U).hom a) := by
  have hi : (extendMap i E).f (p : ℤ) ≫ (B.extendXIso E (rfl : E.f p = (p : ℤ))).hom =
      (A.extendXIso E (rfl : E.f p = (p : ℤ))).hom ≫ i.f p := by
    have h : (extendMap i E).f (p : ℤ) =
        (A.extendXIso E (rfl : E.f p = (p : ℤ))).hom ≫ i.f p ≫
          (B.extendXIso E (rfl : E.f p = (p : ℤ))).inv :=
      extendMap_f i E (rfl : E.f p = (p : ℤ))
    rw [h,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hi (op U)) a

private theorem restrict_value (K : CochainComplex (P (R := R) (T := T)) ℕ) (p : ℕ)
    {V U : Opens T} (h : V ≤ U) (a : ((K.extend E).X (p : ℤ)).obj (op U)) :
    (termIso K p V).hom (((K.extend E).X (p : ℤ)).map (homOfLE h).op a) =
      (K.X p).map (homOfLE h).op ((termIso K p U).hom a) :=
  ConcreteCategory.congr_hom ((K.extendXIso E (rfl : E.f p = (p : ℤ))).hom.naturality (homOfLE h).op) a

private theorem hom_inv_value {U V : ModuleCat.{0} R} (e : U ≅ V) (b : V) :
    e.hom (e.inv b) = b :=
  ConcreteCategory.congr_hom e.inv_hom_id b

private def LocalLiftingLaw {A B : CochainComplex (P (R := R) (T := T)) ℤ}
    (i : A ⟶ B) (p n q : ℤ) : Prop :=
  ∀ (U : Opens T) (x : T), x ∈ U →
    ∀ a : (B.X n).obj (op U),
      (∃ c : (A.X q).obj (op U), (i.f q).app (op U) c = (B.d n q).app (op U) a) →
      ∃ (V : Opens T) (_ : x ∈ V) (h : V ≤ U) (b : (B.X p).obj (op V))
        (c : (A.X n).obj (op V)),
        (B.X n).map (homOfLE h).op a - (B.d p n).app (op V) b = (i.f n).app (op V) c

/-- A local primitive calculation in three consecutive native nonnegative
degrees gives the same sheafified exactness after extension to integers. -/
theorem exactAt {A B : CochainComplex (P (R := R) (T := T)) ℕ} (i : A ⟶ B) (p : ℕ)
    (hlocal : ∀ (U : Opens T) (x : T), x ∈ U →
      ∀ a : (B.X (p+1)).obj (op U),
        (∃ c : (A.X (p+1+1)).obj (op U),
          (i.f (p+1+1)).app (op U) c = (B.d (p+1) (p+1+1)).app (op U) a) →
      ∃ (V : Opens T) (_ : x ∈ V) (h : V ≤ U) (b : (B.X p).obj (op V))
        (c : (A.X (p+1)).obj (op V)),
        (B.X (p+1)).map (homOfLE h).op a - (B.d p (p+1)).app (op V) b =
          (i.f (p+1)).app (op V) c) :
    (((SheafifiedLocalExactness.sheafify R T).mapHomologicalComplex (.up ℤ)).obj
      (cokernel (extendMap i E))).ExactAt ((p+1 : ℕ) : ℤ) := by
  let j := extendMap i E
  have hLocal : LocalLiftingLaw j (p : ℤ) ((p+1 : ℕ) : ℤ) ((p+1+1 : ℕ) : ℤ) := by
    intro U x hx a ha
    let a' := (termIso B (p+1) U).hom a
    have hl : ∃ c : (A.X (p+1+1)).obj (op U),
        (i.f (p+1+1)).app (op U) c = (B.d (p+1) (p+1+1)).app (op U) a' := by
      obtain ⟨d,hd⟩ := ha
      refine ⟨(termIso A (p+1+1) U).hom d, ?_⟩
      rw [← inclusion_value i (p+1+1) U,hd,d_value]
    obtain ⟨V,hxV,hVU,b,c,hproof⟩ := hlocal U x hx a' hl
    let b' := (termIso B p V).inv b
    let c' := (termIso A (p+1) V).inv c
    refine ⟨V,hxV,hVU,b',c',?_⟩
    apply (ModuleCat.mono_iff_injective (termIso B (p+1) V).hom).1 (by infer_instance)
    rw [map_sub,restrict_value,d_value,inclusion_value]
    change (B.X (p+1)).map (homOfLE hVU).op a' -
      (B.d p (p+1)).app (op V) ((termIso B p V).hom b') =
        (i.f (p+1)).app (op V) ((termIso A (p+1) V).hom c')
    rw [hom_inv_value (termIso B p V) b,hom_inv_value (termIso A (p+1) V) c]
    exact hproof

  have hn : ((p+1 : ℕ) : ℤ)+1 = ((p+1+1 : ℕ) : ℤ) := by omega
  have hp : ((p+1 : ℕ) : ℤ)-1 = (p : ℤ) := by omega
  have h := (congrArg₂ (fun a b => LocalLiftingLaw j a ((p+1 : ℕ) : ℤ) b) hp hn).mpr hLocal
  exact PresheafCokernelLocalLift.exactAt R T j ((p+1 : ℕ) : ℤ) h

#print axioms exactAt

end CodexAIGC.PresheafCokernelExtendNat
