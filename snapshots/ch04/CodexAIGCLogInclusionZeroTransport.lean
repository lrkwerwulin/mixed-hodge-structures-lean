import CodexAIGCLogInclusionNonnegative

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.LogInclusionZeroTransport

open CategoryTheory HomologicalComplex Opposite TopologicalSpace
  MixedHodge.PetersSteenbrink.Ch04 LogInclusionPresheaf

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private abbrev E := ComplexShape.embeddingUpNat
private abbrev A := logarithmic D
private abbrev B := punctured D

private def termIso (K : CochainComplex (P (X := X)) ℕ) (p : ℕ) (V : Opens X.space) :
    ((K.extend E).X (p : ℤ)).obj (op V) ≅ (K.X p).obj (op V) :=
  ((evaluation (Opens X.space)ᵒᵖ (ModuleCat.{0} ℂ)).obj (op V)).mapIso
    (K.extendXIso E rfl)

private theorem map_value (p : ℕ) (V : Opens X.space)
    (a : (((A D).extend E).X (p : ℤ)).obj (op V)) :
    (termIso (B D) p V).hom (((mapInt D).f (p : ℤ)).app (op V) a) =
      ((mapNat D).f p).app (op V) ((termIso (A D) p V).hom a) := by
  have he : (mapInt D).f (p : ℤ) ≫ ((B D).extendXIso E (rfl : E.f p = (p : ℤ))).hom =
      ((A D).extendXIso E (rfl : E.f p = (p : ℤ))).hom ≫ (mapNat D).f p := by
    have h := extendMap_f (mapNat D) E (rfl : E.f p = (p : ℤ))
    change (mapInt D).f (p : ℤ) = _ at h
    rw [h,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app he (op V)) a

private theorem differential_value (V : Opens X.space)
    (a : (((B D).extend E).X (0 : ℤ)).obj (op V)) :
    (termIso (B D) 1 V).hom ((((B D).extend E).d (0 : ℤ) 1).app (op V) a) =
      ((B D).d 0 1).app (op V) ((termIso (B D) 0 V).hom a) := by
  have he : ((B D).extend E).d (0 : ℤ) 1 ≫
        ((B D).extendXIso E (i' := (1 : ℤ)) (i := 1) rfl).hom =
      ((B D).extendXIso E (i' := (0 : ℤ)) (i := 0) rfl).hom ≫ (B D).d 0 1 := by
    have h : ((B D).extend E).d (0 : ℤ) 1 =
        ((B D).extendXIso E (i' := (0 : ℤ)) (i := 0) rfl).hom ≫ (B D).d 0 1 ≫
          ((B D).extendXIso E (i' := (1 : ℤ)) (i := 1) rfl).inv :=
      extend_d_eq (B D) E (i' := (0 : ℤ)) (j' := (1 : ℤ)) (i := 0) (j := 1) rfl rfl
    rw [h,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app he (op V)) a

private theorem restriction_value {V W : Opens X.space} (h : W ≤ V)
    (a : (((B D).extend E).X (0 : ℤ)).obj (op V)) :
    (termIso (B D) 0 W).hom ((((B D).extend E).X (0 : ℤ)).map (homOfLE h).op a) =
      ((B D).X 0).map (homOfLE h).op ((termIso (B D) 0 V).hom a) :=
  ConcreteCategory.congr_hom
    (((B D).extendXIso E (i' := (0 : ℤ)) (i := 0) rfl).hom.naturality (homOfLE h).op) a

/-- Transport a sectionwise degree-zero lift through the actual
extension by zero in the original logarithmic inclusion. -/
theorem localLift_zero
    (hlocal : ∀ (V : Opens X.space) (x : X.space), x ∈ V →
      ∀ (a : HolomorphicForm X ((V : Set X.space) ∩ D.openComplement) 0)
        (b : LogarithmicForm D V 1),
        b.val = formDerivative X ((V : Set X.space) ∩ D.openComplement) 0 a →
        ∃ (W : Opens X.space) (_ : x ∈ W) (hWV : W ≤ V) (u : LogarithmicForm D W 0),
          formRestrict X (Set.inter_subset_inter_left (D.openComplement : Set X.space) hWV) 0 a =
            u.val) :
    LogInclusionNonnegative.LocalLiftAt D 0 := by
  intro V x hx a ha
  obtain ⟨c,hc⟩ := ha
  let a' := (termIso (B D) 0 V).hom a
  let c' := (termIso (A D) 1 V).hom c
  have he : ((mapNat D).f 1).app (op V) c' = ((B D).d 0 1).app (op V) a' := by
    rw [← map_value D 1 V c, ← differential_value D V a]
    exact congrArg (fun t => (termIso (B D) 1 V).hom t) hc
  have hdiff : (B D).d 0 1 = puncturedD D 0 :=
    CochainComplex.of_d (puncturedFormPresheaf D) (puncturedD D) 0
  rw [hdiff] at he
  change c'.val = formDerivative X ((V : Set X.space) ∩ D.openComplement) 0 a' at he
  obtain ⟨W,hxW,hWV,u,hu⟩ := hlocal V x hx a' c' he
  let u' := (termIso (A D) 0 W).inv u
  refine ⟨W,hxW,hWV,0,u',?_⟩
  rw [map_zero,sub_zero]
  apply (ModuleCat.mono_iff_injective (termIso (B D) 0 W).hom).1 (by infer_instance)
  have huu : (termIso (A D) 0 W).hom u' = u :=
    ConcreteCategory.congr_hom (termIso (A D) 0 W).inv_hom_id u
  have hout := (map_value D 0 W u').trans
    (congrArg (fun b => ((mapNat D).f 0).app (op W) b) huu)
  exact (restriction_value D hWV a).trans (hu.trans hout.symm)

#print axioms localLift_zero

end CodexAIGC.LogInclusionZeroTransport
