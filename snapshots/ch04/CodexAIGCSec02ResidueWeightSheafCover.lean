import CodexAIGCSec02ResidueFoundation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits

namespace CodexAIGC.Sec02ResidueWeightSheafCover

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData

private theorem arrow_cast {C : Type*} [Category C] {Y : C} {P Q : Subobject Y} (h : P = Q) :
    eqToHom (congrArg (fun S : Subobject Y => (S : C)) h) ≫ Q.arrow = P.arrow := by
  cases h
  simp

/-- The sheafification of the original weight presheaf maps
epimorphically to the specified term of the original weight subcomplex. -/
theorem exists_epi_cover {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (m : ℤ) (p : ℕ) :
    ∃ c : logWeightSheaf D p m ⟶ (logWeightSubcomplex D m : Complex ℂ X.space).X (p : ℤ),
      Epi c ∧ c ≫ (logWeightSubcomplex D m).arrow.f (p : ℤ) =
        logWeightSheafInclusion D p m ≫ (logarithmicTermIso D p).inv := by
  let e := logarithmicTermIso D p
  let u := (logWeightSubcomplex D m).arrow.f (p : ℤ) ≫ e.hom
  let v := logWeightSheafInclusion D p m
  haveI : Mono u := by dsimp only [u]; infer_instance
  have h : imageSubobject u = imageSubobject v :=
    Classical.choose_spec (exists_logWeightSubcomplex D m) p
  have h' : imageSubobject v = Subobject.mk u := h.symm.trans (imageSubobject_mono u)
  let α := eqToIso (congrArg (fun P : Subobject (logarithmicFormSheaf D p) => (P : ModuleSheaf ℂ X.space)) h')
    ≪≫ Subobject.underlyingIso u
  have hα : α.hom ≫ u = (imageSubobject v).arrow := by
    change (eqToHom (congrArg (fun P : Subobject (logarithmicFormSheaf D p) => (P : ModuleSheaf ℂ X.space)) h') ≫
      (Subobject.underlyingIso u).hom) ≫ u = _
    rw [Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]
    exact arrow_cast h'
  let c := factorThruImageSubobject v ≫ α.hom
  have hc : c ≫ u = v := by
    dsimp only [c]
    rw [Category.assoc, hα, imageSubobject_arrow_comp]
  refine ⟨c, inferInstance, ?_⟩
  apply (cancel_mono e.hom).1
  simpa only [u, e, v, Category.assoc, Iso.inv_hom_id, Category.comp_id] using hc

#print axioms exists_epi_cover

end CodexAIGC.Sec02ResidueWeightSheafCover
