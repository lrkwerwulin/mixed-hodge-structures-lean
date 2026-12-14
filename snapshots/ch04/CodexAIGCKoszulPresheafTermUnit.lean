import CodexAIGCKoszulPresheafClass
import Mathlib.Topology.Sheaves.Sheafify

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MonoidalCategory
open scoped TensorProduct

namespace CodexAIGC.KoszulCohomologyNaturality

variable {T : TopCat.{0}} {P Q P' Q' : T.Presheaf (ModuleCat ℚ)}

def presheafTermMap (r : P ⟶ P') (s : Q ⟶ Q') (a q : ℕ) :
    presheafTerm P Q a q ⟶ presheafTerm P' Q' a q where
  app U := (SymmetricPowerStalk.power a).map (r.app U) ⊗ₘ
    (ExteriorPowerStalk.power q).map (s.app U)
  naturality := by
    intro U V j
    have h (A B : T.Presheaf (ModuleCat ℚ)) :
        (presheafTerm A B a q).map j =
          (SymmetricPowerStalk.power a).map (A.map j) ⊗ₘ (ExteriorPowerStalk.power q).map (B.map j) := by
      change ((SymmetricPowerStalk.power a).map (A.map j) ▷
        (ExteriorPowerStalk.power q).obj (B.obj U)) ≫
          ((SymmetricPowerStalk.power a).obj (A.obj V) ◁
            (ExteriorPowerStalk.power q).map (B.map j)) = _
      rw [← tensorHom_def]
    rw [h P Q, h P' Q']
    have hc {A B C E G I : ModuleCat ℚ} (f : A ⟶ B) (g : B ⟶ C) (u : E ⟶ G) (v : G ⟶ I) :
        (f ⊗ₘ u) ≫ (g ⊗ₘ v) = (f ≫ g) ⊗ₘ (u ≫ v) := by
      apply ModuleCat.hom_ext
      change (TensorProduct.map g.hom v.hom).comp (TensorProduct.map f.hom u.hom) =
        TensorProduct.map (g.hom.comp f.hom) (v.hom.comp u.hom)
      rw [TensorProduct.map_comp]
    rw [hc, hc, ← Functor.map_comp, ← Functor.map_comp, r.naturality, s.naturality,
      Functor.map_comp, Functor.map_comp]

theorem presheafTermMap_pure (r : P ⟶ P') (s : Q ⟶ Q') (a q : ℕ)
    (U : (Opens T)ᵒᵖ) (v : Fin a → P.obj U) (w : Fin q → Q.obj U) :
    (presheafTermMap r s a q).app U
      (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ q w) =
      SymmetricPower.tprod ℚ (fun i => r.app U (v i)) ⊗ₜ[ℚ]
        exteriorPower.ιMulti ℚ q (fun i => s.app U (w i)) := by
  change ((SymmetricPowerStalk.power a).map (r.app U) ⊗ₘ
    (ExteriorPowerStalk.power q).map (s.app U))
      (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ q w) = _
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul]
  exact congrArg₂ (fun x y => x ⊗ₜ[ℚ] y)
    (SymmetricPowerMap.map_tprod (r.app U).hom v)
    (exteriorPower.map_apply_ιMulti (s.app U).hom w)

def presheafTermStalkIso (P Q : T.Presheaf (ModuleCat ℚ)) (a q : ℕ) (x : T) :
    (presheafTerm P Q a q).stalk x ≅
      tensorObj ((SymmetricPowerStalk.power a).obj (P.stalk x))
        ((ExteriorPowerStalk.power q).obj (Q.stalk x)) :=
  ModuleTensorStalk.iso _ _ x ≪≫
    tensorIso (SymmetricPowerStalk.iso P x a) (ExteriorPowerStalk.iso Q x q)

theorem presheafTermStalkIso_pure (P Q : T.Presheaf (ModuleCat ℚ)) (a q : ℕ)
    (x : T) (U : Opens T) (hx : x ∈ U) (v : Fin a → P.obj (op U)) (w : Fin q → Q.obj (op U)) :
    (presheafTermStalkIso P Q a q x).hom ((presheafTerm P Q a q).germ U x hx
      (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ q w)) =
      SymmetricPower.tprod ℚ (fun i => P.germ U x hx (v i)) ⊗ₜ[ℚ]
        exteriorPower.ιMulti ℚ q (fun i => Q.germ U x hx (w i)) := by
  change ((SymmetricPowerStalk.iso P x a).hom ⊗ₘ (ExteriorPowerStalk.iso Q x q).hom)
    ((ModuleTensorStalk.iso (P ⋙ SymmetricPowerStalk.power a) (Q ⋙ ExteriorPowerStalk.power q) x).hom
      ((presheafTerm P Q a q).germ U x hx
        (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ q w))) = _
  rw [ModuleTensorStalk.iso_hom_germ_tmul, ModuleCat.MonoidalCategory.tensorHom_tmul]
  exact congrArg₂ (fun x y => x ⊗ₜ[ℚ] y)
    (SymmetricPowerStalk.iso_hom_germ_tprod P x a U hx v)
    (ExteriorPowerStalk.iso_hom_germ_wedge Q x q U hx w)

set_option maxHeartbeats 750000 in
theorem presheafTermStalkIso_natural (r : P ⟶ P') (s : Q ⟶ Q') (a q : ℕ) (x : T) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x).map (presheafTermMap r s a q) ≫
        (presheafTermStalkIso P' Q' a q x).hom =
      (presheafTermStalkIso P Q a q x).hom ≫
        ((SymmetricPowerStalk.power a).map ((TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x).map r) ⊗ₘ
          (ExteriorPowerStalk.power q).map ((TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x).map s)) := by
  let F := TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x
  apply (presheafTerm P Q a q).stalk_hom_ext
  intro U hx
  apply ModuleCat.hom_ext
  apply SymmetricPowerMap.tensor_ext
  intro v w
  change (presheafTermStalkIso P' Q' a q x).hom
    (F.map (presheafTermMap r s a q) ((presheafTerm P Q a q).germ U x hx
      (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ q w))) =
    ((SymmetricPowerStalk.power a).map (F.map r) ⊗ₘ (ExteriorPowerStalk.power q).map (F.map s))
      ((presheafTermStalkIso P Q a q x).hom ((presheafTerm P Q a q).germ U x hx
        (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ q w)))
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, presheafTermMap_pure]
  refine (presheafTermStalkIso_pure P' Q' a q x U hx
    (fun i => r.app (op U) (v i)) (fun i => s.app (op U) (w i))).trans ?_
  have h₁ := presheafTermStalkIso_pure P Q a q x U hx v w
  refine Eq.trans ?_ (congrArg (fun z => (((SymmetricPowerStalk.power a).map (F.map r)) ⊗ₘ
    ((ExteriorPowerStalk.power q).map (F.map s))) z) h₁).symm
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul]
  have hv : (fun i => P'.germ U x hx (r.app (op U) (v i))) =
      fun i => F.map r (P.germ U x hx (v i)) :=
    funext fun i => (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx r (v i)).symm
  have hw : (fun i => Q'.germ U x hx (s.app (op U) (w i))) =
      fun i => F.map s (Q.germ U x hx (w i)) :=
    funext fun i => (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx s (w i)).symm
  exact congrArg₂ (fun m n => m ⊗ₜ[ℚ] n)
    ((congrArg (SymmetricPower.tprod ℚ) hv).trans
      (SymmetricPowerMap.map_tprod (F.map r).hom (fun i => P.germ U x hx (v i))).symm)
    ((congrArg (exteriorPower.ιMulti ℚ q) hw).trans
      (exteriorPower.map_apply_ιMulti (F.map s).hom (fun i => Q.germ U x hx (w i))).symm)

/-- Sheafification of the power tensor is unchanged by applying the two sheafification units first. -/
def presheafTermUnitIso (P Q : T.Presheaf (ModuleCat ℚ)) (a q : ℕ) :
    (presheafToSheaf (Opens.grothendieckTopology T) (ModuleCat ℚ)).obj (presheafTerm P Q a q) ≅
      (presheafToSheaf (Opens.grothendieckTopology T) (ModuleCat ℚ)).obj
        (presheafTerm ((presheafToSheaf (Opens.grothendieckTopology T) (ModuleCat ℚ)).obj P).obj
          ((presheafToSheaf (Opens.grothendieckTopology T) (ModuleCat ℚ)).obj Q).obj a q) := by
  let J := Opens.grothendieckTopology T
  let S := presheafToSheaf J (ModuleCat ℚ)
  let η := (sheafificationAdjunction J (ModuleCat ℚ)).unit
  let l := presheafTermMap (η.app P) (η.app Q) a q
  let H := sheafToPresheaf J (ModuleCat ℚ)
  haveI : IsIso (S.map l) := by
    apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso (S.map l)).mpr
    intro x
    let F := TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x
    haveI : IsIso (F.map (η.app P)) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat ℚ) P
    haveI : IsIso (F.map (η.app Q)) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat ℚ) Q
    haveI : IsIso (F.map l) := by
      have h := presheafTermStalkIso_natural (η.app P) (η.app Q) a q x
      haveI : IsIso (F.map l ≫ (presheafTermStalkIso _ _ a q x).hom) := by
        rw [h]
        infer_instance
      exact IsIso.of_isIso_comp_right (F.map l) (presheafTermStalkIso _ _ a q x).hom
    haveI : IsIso (F.map (η.app (presheafTerm P Q a q))) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat ℚ) _
    haveI : IsIso (F.map (η.app (presheafTerm (S.obj P).obj (S.obj Q).obj a q))) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat ℚ) _
    have h := congrArg F.map (η.naturality l)
    simp only [Functor.map_comp] at h
    change F.map l ≫ F.map (η.app (presheafTerm (S.obj P).obj (S.obj Q).obj a q)) =
      F.map (η.app (presheafTerm P Q a q)) ≫ F.map (H.map (S.map l)) at h
    haveI : IsIso (F.map (η.app (presheafTerm P Q a q)) ≫ F.map (H.map (S.map l))) := by
      rw [← h]
      infer_instance
    exact IsIso.of_isIso_comp_left (F.map (η.app (presheafTerm P Q a q))) (F.map (H.map (S.map l)))
  exact asIso (S.map l)

#print axioms presheafTermStalkIso_natural
#print axioms presheafTermUnitIso

end CodexAIGC.KoszulCohomologyNaturality

