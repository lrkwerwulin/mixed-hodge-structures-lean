import CodexAIGCKoszulIntersectionActive
import CodexAIGCKoszulIntersectionModelSheaf
import Mathlib.Topology.Sheaves.Sheafify

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.KoszulIntersectionPresheaf

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open IntersectionDeterminant

variable {X : AnalyticManifold}

private def reindex {ι κ : Type} (e : ι ≃ κ) : (κ → ℚ) ≃ₗ[ℚ] (ι → ℚ) where
  toFun c := c ∘ e
  invFun c := c ∘ e.symm
  left_inv c := funext fun j => congrArg c (e.apply_symm_apply j)
  right_inv c := funext fun i => congrArg c (e.symm_apply_apply i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def activeStalkIso (D : SimpleNormalCrossingDivisor X) (x : X.space) :
    (sections D 1).stalk x ≅ ModuleCat.of ℚ (Active D x → ℚ) :=
  stalkIso D 1 x ≪≫ (reindex (oneEquiv D x)).toModuleIso

private def expectedIso (D : SimpleNormalCrossingDivisor X) (q : ℕ) (x : X.space) :
    TopCat.Presheaf.stalk (sections D 1 ⋙ ExteriorPowerStalk.power q) x ≅
      ModuleCat.of ℚ (Fibre D q x → ℚ) := by
  classical
  exact ExteriorPowerStalk.iso (sections D 1) x q ≪≫
    (ExteriorPowerStalk.power q).mapIso (activeStalkIso D x) ≪≫
    (coordinateIso q).toModuleIso ≪≫ (reindex (fibreEquiv D q x)).toModuleIso

private theorem column_fibre (D : SimpleNormalCrossingDivisor X) (q : ℕ) (x : X.space)
    (I : Fibre D q x) (j : Fin q) :
    column D q j (fibrePoint D q x I) =
      fibrePoint D 1 x (oneLabel (Set.powersetCard.ofFinEmbEquiv.symm (fibreEquiv D q x I) j)) := by
  let i := I.val.val.orderEmbOfFin I.val.prop j
  let a : Active D x := ⟨i, I.property i (Finset.orderEmbOfFin_mem I.val.val I.val.prop j)⟩
  have h : a = Set.powersetCard.ofFinEmbEquiv.symm (fibreEquiv D q x I) j :=
    Subtype.ext (orderedActive I j).symm
  calc
    _ = fibrePoint D 1 x (oneLabel a) := rfl
    _ = _ := congrArg (fun k => fibrePoint D 1 x (oneLabel k)) h

set_option maxHeartbeats 1200000 in
/-- On a stalk the determinant on multiple intersections is the exterior
basis coordinate isomorphism on the actual active divisors. -/
theorem stalk_determinant (D : SimpleNormalCrossingDivisor X) (q : ℕ) (x : X.space) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x).map (determinant D q) ≫ (stalkIso D q x).hom =
      (expectedIso D q x).hom := by
  classical
  let F := TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x
  let P : TopCat.Presheaf (ModuleCat ℚ) X.space := sections D 1 ⋙ ExteriorPowerStalk.power q
  apply P.stalk_hom_ext
  intro U hx
  apply ModuleCat.hom_ext
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  funext I
  let z := exteriorPower.ιMulti ℚ q v
  change evalStalk D q x (F.map (determinant D q) (P.germ U x hx z)) I =
    (expectedIso D q x).hom (P.germ U x hx z) I
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  refine (evalStalk_germ D q x U hx ((determinant D q).app (op U) z) I).trans ?_
  refine (determinant_value D q U v ⟨fibrePoint D q x I,hx⟩).trans ?_
  let k := activeStalkIso D x
  let e := ExteriorPowerStalk.iso (sections D 1) x q
  let J := fibreEquiv D q x I
  change _ =
    coordinateIso q ((exteriorPower.map q k.hom.hom) (e.hom (P.germ U x hx z))) J
  have hv : e.hom (P.germ U x hx z) = exteriorPower.ιMulti ℚ q
      (fun i => (sections D 1).germ U x hx (v i)) :=
    ExteriorPowerStalk.iso_hom_germ_wedge (sections D 1) x q U hx v
  rw [hv, exteriorPower.map_apply_ιMulti, coordinateIso_pure]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  let a : LocallyConstant (preimage D 1 U) ℚ := v i
  let K := oneLabel (Set.powersetCard.ofFinEmbEquiv.symm J j)
  have hcol : column D q j (fibrePoint D q x I) = fibrePoint D 1 x K :=
    column_fibre D q x I j
  have hx' : column D q j (fibrePoint D q x I) ∈ preimage D 1 U := by
    rw [hcol]
    exact hx
  change a ⟨column D q j (fibrePoint D q x I), hx'⟩ =
    evalStalk D 1 x ((sections D 1).germ U x hx a) K
  rw [evalStalk_germ D 1 x U hx a K]
  exact congrArg (fun y : preimage D 1 U => a y) (Subtype.ext hcol)

set_option maxHeartbeats 750000 in
/-- Sheafified exterior powers record the pushforward on the labeled
multiple intersections, with the original intersection maps. -/
def exteriorSheafIso (D : SimpleNormalCrossingDivisor X) (q : ℕ) :
    (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℚ)).obj
      ((sectionsSheaf D 1).obj ⋙ ExteriorPowerStalk.power q) ≅ sectionsSheaf D q := by
  let J := Opens.grothendieckTopology X.space
  let S := presheafToSheaf J (ModuleCat ℚ)
  let H := sheafToPresheaf J (ModuleCat ℚ)
  let η := (sheafificationAdjunction J (ModuleCat ℚ)).unit
  let l := determinant D q
  let P : TopCat.Presheaf (ModuleCat ℚ) X.space := sections D 1 ⋙ ExteriorPowerStalk.power q
  let Q := sections D q
  haveI : IsIso (S.map l) := by
    apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso (S.map l)).mpr
    intro x
    let F := TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x
    haveI : IsIso (F.map l ≫ (stalkIso D q x).hom) := by rw [stalk_determinant D q x]; infer_instance
    haveI : IsIso (F.map l) := IsIso.of_isIso_comp_right (F.map l) (stalkIso D q x).hom
    haveI : IsIso (F.map (η.app P)) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat ℚ) P
    haveI : IsIso (F.map (η.app Q)) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat ℚ) Q
    have h := congrArg F.map (η.naturality l)
    simp only [Functor.map_comp] at h
    change F.map l ≫ F.map (η.app Q) = F.map (η.app P) ≫ F.map (H.map (S.map l)) at h
    haveI : IsIso (F.map (η.app P) ≫ F.map (H.map (S.map l))) := by
      rw [← h]
      infer_instance
    exact IsIso.of_isIso_comp_left (F.map (η.app P)) (F.map (H.map (S.map l)))
  exact asIso (S.map l) ≪≫ asIso ((sheafificationAdjunction J (ModuleCat ℚ)).counit.app (sectionsSheaf D q))

#print axioms stalk_determinant
#print axioms exteriorSheafIso

end CodexAIGC.KoszulIntersectionPresheaf

