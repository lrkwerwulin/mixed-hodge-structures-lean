import CodexAIGCFieldIsomorphisms
import CodexAIGCPetersSteenbrinkCh04PencilLerayHodge

/-! Actual Tate tensors for arbitrary existing MHS objects, and the natural
edge and Gysin maps used to normalize the isomorphisms in Theorem 4.26. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

def tateMHSCat (H : FieldMixedHodgeCat ℚ) (w : ℤ) : FieldMixedHodgeCat ℚ := by
  let M := (RationalTateTensor.moduleFunctor ℚ w).obj H.carrier
  let e := RationalTateTensor.basisEquiv ℚ w H.carrier
  letI : FiniteDimensional ℚ M := FiniteDimensional.of_injective e.toLinearMap e.injective
  exact {
    carrier := M
    hodge := {
      weight := {
        step := fun m => (H.hodge.weight.step (m+2*w)).map e.symm.toLinearMap
        monotone := by
          exact ((H.hodge.weight.shift (2*w)).map e.symm.toLinearMap e.symm.surjective).monotone
        bounded := by
          exact ((H.hodge.weight.shift (2*w)).map e.symm.toLinearMap e.symm.surjective).bounded }
      hodge := {
        step := fun p => (H.hodge.hodge.step (p+w)).map (e.symm.toLinearMap.baseChange ℂ)
        antitone := by
          exact ((H.hodge.hodge.shift w).map (e.symm.toLinearMap.baseChange ℂ)
            (e.symm.baseChange ℚ ℂ _ _).surjective).antitone
        bounded := by
          exact ((H.hodge.hodge.shift w).map (e.symm.toLinearMap.baseChange ℂ)
            (e.symm.baseChange ℚ ℂ _ _).surjective).bounded }
      graded_pure := by
        exact (FieldMixedMapTransport.push (H.hodge.tateShift w) e.symm).graded_pure } }

def tateMHSMap {H K : FieldMixedHodgeCat ℚ} (u : H ⟶ K) (w : ℤ) :
    tateMHSCat H w ⟶ tateMHSCat K w where
  linear := ((RationalTateTensor.moduleFunctor ℚ w).map (ModuleCat.ofHom u.linear)).hom
  weight_preserves := by
    let eH := RationalTateTensor.basisEquiv ℚ w H.carrier
    let eK := RationalTateTensor.basisEquiv ℚ w K.carrier
    let v := ((RationalTateTensor.moduleFunctor ℚ w).map (ModuleCat.ofHom u.linear)).hom
    have hv : v.comp eH.symm.toLinearMap = eK.symm.toLinearMap.comp u.linear := by
      ext x
      apply eK.injective
      change eK (v (eH.symm x)) = eK (eK.symm (u.linear x))
      rw [RationalTateTensor.basisEquiv_naturality]
      simp only [ModuleCat.hom_ofHom, LinearEquiv.apply_symm_apply]
      change u.linear (eH (eH.symm x)) = u.linear x
      rw [LinearEquiv.apply_symm_apply]
    intro n
    change ((H.hodge.weight.step (n+2*w)).map eH.symm.toLinearMap).map v ≤
      (K.hodge.weight.step (n+2*w)).map eK.symm.toLinearMap
    rw [← Submodule.map_comp, hv, Submodule.map_comp]
    exact Submodule.map_mono (u.weight_preserves (n+2*w))
  hodge_preserves := by
    let eH := RationalTateTensor.basisEquiv ℚ w H.carrier
    let eK := RationalTateTensor.basisEquiv ℚ w K.carrier
    let v := ((RationalTateTensor.moduleFunctor ℚ w).map (ModuleCat.ofHom u.linear)).hom
    have hv : v.comp eH.symm.toLinearMap = eK.symm.toLinearMap.comp u.linear := by
      ext x
      apply eK.injective
      change eK (v (eH.symm x)) = eK (eK.symm (u.linear x))
      rw [RationalTateTensor.basisEquiv_naturality]
      simp only [ModuleCat.hom_ofHom, LinearEquiv.apply_symm_apply]
      change u.linear (eH (eH.symm x)) = u.linear x
      rw [LinearEquiv.apply_symm_apply]
    intro p
    change ((H.hodge.hodge.step (p+w)).map (eH.symm.toLinearMap.baseChange ℂ)).map
      (v.baseChange ℂ) ≤ (K.hodge.hodge.step (p+w)).map (eK.symm.toLinearMap.baseChange ℂ)
    rw [← Submodule.map_comp, ← LinearMap.baseChange_comp, hv,
      LinearMap.baseChange_comp, Submodule.map_comp]
    exact Submodule.map_mono (u.hodge_preserves (p+w))

def tateVarietyComparison (U : SmoothVariety) (k w : ℤ) :
    tateMHSCat (varietyMHSCat U k) w ≅ twistedVarietyMHSCat U k w where
  hom := {
    linear := LinearMap.id
    weight_preserves := by
      intro n
      simp [tateMHSCat, twistedVarietyMHSCat, twistedVarietyMHS, varietyMHSCat]
    hodge_preserves := by
      intro p
      simp [tateMHSCat, twistedVarietyMHSCat, twistedVarietyMHS, varietyMHSCat] }
  inv := {
    linear := LinearMap.id
    weight_preserves := by
      intro n
      simp [tateMHSCat, twistedVarietyMHSCat, twistedVarietyMHS, varietyMHSCat]
    hodge_preserves := by
      intro p
      simp [tateMHSCat, twistedVarietyMHSCat, twistedVarietyMHS, varietyMHSCat] }
  hom_inv_id := by
    apply fieldMixedHodgeMorphism_ext
    rfl
  inv_hom_id := by
    apply fieldMixedHodgeMorphism_ext
    rfl

def pencilE2ToQuotient (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (hA : PencilAdjunctionIsos P)
    (p : ℕ) (q : ℤ) :
    pencilE2MHSCat P s F hA p q ⟶ pencilLerayQuotient P s F ((p : ℤ)+q) p where
  linear := (pencilE2QuotientIso P s F hA p q).hom.hom
  weight_preserves := by
    intro n
    let e := (pencilE2QuotientIso P s F hA p q).toLinearEquiv
    let H := (pencilLerayQuotient P s F ((p : ℤ)+q) p).hodge
    change ((H.weight.step n).map e.symm.toLinearMap).map e.toLinearMap ≤ H.weight.step n
    have he : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
      ext x
      exact e.apply_symm_apply x
    simpa only [← Submodule.map_comp, he, Submodule.map_id] using
      (le_refl (H.weight.step n))
  hodge_preserves := by
    intro n
    let e := (pencilE2QuotientIso P s F hA p q).toLinearEquiv
    let H := (pencilLerayQuotient P s F ((p : ℤ)+q) p).hodge
    change ((H.hodge.step n).map (e.symm.toLinearMap.baseChange ℂ)).map
      (e.toLinearMap.baseChange ℂ) ≤ H.hodge.step n
    have he : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
      ext x
      exact e.apply_symm_apply x
    simpa only [← Submodule.map_comp, ← LinearMap.baseChange_comp,
      he, LinearMap.baseChange_id, Submodule.map_id] using (le_refl (H.hodge.step n))

theorem pencilE2ToQuotient_isIso (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (hA : PencilAdjunctionIsos P)
    (p : ℕ) (q : ℤ) : IsIso (pencilE2ToQuotient P s F hA p q) := by
  let e := FieldMixedHodgeCat.isoOfBijective
    (pencilE2ToQuotient P s F hA p q)
    (pencilE2QuotientIso P s F hA p q).toLinearEquiv.bijective
  change IsIso e.hom
  infer_instance

def pencilE2QuotientMHSIso (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (hA : PencilAdjunctionIsos P)
    (p : ℕ) (q : ℤ) :
    pencilE2MHSCat P s F hA p q ≅ pencilLerayQuotient P s F ((p : ℤ)+q) p := by
  letI := pencilE2ToQuotient_isIso P s F hA p q
  exact asIso (pencilE2ToQuotient P s F hA p q)

def pencilEdgePage (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (hA : PencilAdjunctionIsos P) (m : ℤ) :
    varietyMHSCat P.total.variety m ⟶ pencilE2MHSCat P s F hA 0 m :=
  (varietyDegreeMHSIso P.total.variety m (0+m) (by omega)).hom ≫
    FieldMixedHodgeCat.cokernelArrow (pencilLerayStepMap P s F (0+m) 0) ≫
      (pencilE2QuotientMHSIso P s F hA 0 m).inv

theorem pencilLastQuotient_isIso (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (m : ℤ) :
    IsIso (FieldMixedHodgeCat.cokernelArrow (pencilLerayStepMap P s F m 2)) := by
  have hz : pencilLerayStepMap P s F m 2 = 0 := by
    exact FieldMixedHodgeCat.zeroObjectIsZero.eq_of_src _ _
  exact CokernelCofork.IsColimit.isIso_π
    (FieldMixedHodgeCat.cokernelCofork (pencilLerayStepMap P s F m 2))
    (FieldMixedHodgeCat.cokernelCoforkIsColimit (pencilLerayStepMap P s F m 2)) hz

def pencilColumnTwoInclusion (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (hA : PencilAdjunctionIsos P) (m : ℤ) :
    pencilE2MHSCat P s F hA 2 m ⟶ varietyMHSCat P.total.variety (m+2) := by
  letI := pencilLastQuotient_isIso P s F (2+m)
  exact (pencilE2QuotientMHSIso P s F hA 2 m).hom ≫
    (asIso (FieldMixedHodgeCat.cokernelArrow (pencilLerayStepMap P s F (2+m) 2))).inv ≫
      pencilLerayInclusion P s F (2+m) 2 ≫
        (varietyDegreeMHSIso P.total.variety (2+m) (m+2) (by omega)).hom

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
