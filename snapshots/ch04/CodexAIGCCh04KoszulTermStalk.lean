import CodexAIGCKoszulConstructionBase
import CodexAIGCExteriorPowerStalk
import CodexAIGCModuleTensorStalk
import Mathlib.Topology.Sheaves.Sheafify

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MonoidalCategory
open scoped TensorProduct

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

/-- The holomorphic sections used in the rational Koszul complex. -/
def koszulHolomorphicRational (X : AnalyticManifold) :
    TopCat.Presheaf (ModuleCat ℚ) X.space where
  obj V := ModuleCat.of ℚ (HolomorphicFunction X V.unop)
  map u := ModuleCat.ofHom ((functionRestrict X (leOfHom u.unop)).toLinearMap.restrictScalars ℚ)
  map_id V := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    rfl
  map_comp u v := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    rfl

/-- The rational group-completion sections used in the rational Koszul complex. -/
def koszulDivisorialRational {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    TopCat.Presheaf (ModuleCat ℚ) X.space where
  obj V := ModuleCat.of ℚ (DivisorialGroupRationalRaw D V.unop)
  map u := ModuleCat.ofHom (rationalGroupRestriction D (leOfHom u.unop))
  map_id V := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact CodexAIGC.ScalarTensorMap.functor_id
      (groupCompletionPresheaf (divisorialMonoidSheaf D)) V z
  map_comp u v := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    let G := groupCompletionPresheaf (divisorialMonoidSheaf D)
    change ScalarTensorMap.map ((G.map (u ≫ v)).hom) z =
      ScalarTensorMap.map ((G.map v).hom) (ScalarTensorMap.map ((G.map u).hom) z)
    rw [Functor.map_comp]
    exact (ScalarTensorMap.map_comp (G.map u).hom (G.map v).hom z).symm

private abbrev tensorPresheaf {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (a q : ℕ) :=
  ModuleTensorStalk.tensorPresheaf (koszulHolomorphicRational X ⋙ SymmetricPowerStalk.power a)
    (koszulDivisorialRational D ⋙ ExteriorPowerStalk.power q)

set_option maxHeartbeats 400000 in
private def koszulPresheafIso {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (a q : ℕ) : koszulTermPresheaf D a q ≅ tensorPresheaf D a q := by
  refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
  intro U V j
  simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  apply ModuleCat.hom_ext
  apply SymmetricPowerMap.tensor_ext
  intro f y
  have h := (Classical.choose_spec (exists_koszulRawRestriction D a q (leOfHom j.unop))).1 f y
  change _ = (SymmetricPowerStalk.power a).map ((koszulHolomorphicRational X).map j)
    (SymmetricPower.tprod ℚ f) ⊗ₜ[ℚ]
      (ExteriorPowerStalk.power q).map ((koszulDivisorialRational D).map j)
        (exteriorPower.ιMulti ℚ q y)
  exact h.trans (congrArg₂ (fun v w => v ⊗ₜ[ℚ] w)
    (SymmetricPowerMap.map_tprod ((koszulHolomorphicRational X).map j).hom f).symm
    (exteriorPower.map_apply_ιMulti ((koszulDivisorialRational D).map j).hom y).symm)

/-- Stalk comparison for the actual sheafified term of the rational Koszul
complex. Both factors use the section restrictions of the original complex. -/
def koszulTermStalkIso {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (a q : ℕ) (x : X.space) :
    TopCat.Presheaf.stalk (koszulTermSheaf D a q).obj x ≅
      tensorObj ((SymmetricPowerStalk.power a).obj ((koszulHolomorphicRational X).stalk x))
        ((ExteriorPowerStalk.power q).obj ((koszulDivisorialRational D).stalk x)) := by
  let F := TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x
  let P := koszulTermPresheaf D a q
  haveI : IsIso (F.map (koszulTermUnit D a q)) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat ℚ) P
  exact (asIso (F.map (koszulTermUnit D a q))).symm ≪≫ F.mapIso (koszulPresheafIso D a q) ≪≫
    ModuleTensorStalk.iso _ _ x ≪≫ tensorIso (SymmetricPowerStalk.iso _ x a)
      (ExteriorPowerStalk.iso _ x q)

set_option maxHeartbeats 400000 in
/-- The Koszul comparison sends a germ of an original generator to the
symmetric product of the holomorphic germs tensored with the wedge of the
divisorial germs. -/
theorem koszulTermStalkIso_hom_germ {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (a q : ℕ) (x : X.space) (U : Opens X.space) (hx : x ∈ U)
    (f : Fin a → HolomorphicFunction X U) (y : Fin q → DivisorialGroupRationalRaw D U) :
    (koszulTermStalkIso D a q x).hom
      (TopCat.Presheaf.germ (koszulTermSheaf D a q).obj U x hx
        ((koszulTermUnit D a q).app (op U) (koszulPureTensor D a q U f y))) =
      SymmetricPower.tprod ℚ (fun i => (koszulHolomorphicRational X).germ U x hx (f i)) ⊗ₜ[ℚ]
        exteriorPower.ιMulti ℚ q (fun i => (koszulDivisorialRational D).germ U x hx (y i)) := by
  let F := TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x
  let P := koszulTermPresheaf D a q
  let u := koszulTermUnit D a q
  let z : P.obj (op U) := koszulPureTensor D a q U f y
  haveI : IsIso (F.map u) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat ℚ) P
  have hu := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx u z
  have hinv : inv (F.map u)
      (TopCat.Presheaf.germ (koszulTermSheaf D a q).obj U x hx (u.app (op U) z)) =
      P.germ U x hx z := by
    rw [← hu]
    exact ConcreteCategory.congr_hom (IsIso.hom_inv_id (F.map u)) (P.germ U x hx z)
  have hraw : F.map (koszulPresheafIso D a q).hom (P.germ U x hx z) =
      (tensorPresheaf D a q).germ U x hx z :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx (koszulPresheafIso D a q).hom z
  let c := ModuleTensorStalk.iso (koszulHolomorphicRational X ⋙ SymmetricPowerStalk.power a)
    (koszulDivisorialRational D ⋙ ExteriorPowerStalk.power q) x
  let e := tensorIso (SymmetricPowerStalk.iso (koszulHolomorphicRational X) x a)
    (ExteriorPowerStalk.iso (koszulDivisorialRational D) x q)
  change e.hom (c.hom (F.map (koszulPresheafIso D a q).hom (inv (F.map u)
    (TopCat.Presheaf.germ (koszulTermSheaf D a q).obj U x hx (u.app (op U) z))))) = _
  rw [hinv, hraw]
  change ((SymmetricPowerStalk.iso (koszulHolomorphicRational X) x a).hom ⊗ₘ
      (ExteriorPowerStalk.iso (koszulDivisorialRational D) x q).hom)
    ((ModuleTensorStalk.iso _ _ x).hom ((tensorPresheaf D a q).germ U x hx
      (SymmetricPower.tprod ℚ f ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ q y))) = _
  rw [ModuleTensorStalk.iso_hom_germ_tmul, ModuleCat.MonoidalCategory.tensorHom_tmul]
  exact congrArg₂ (fun v w => v ⊗ₜ[ℚ] w)
    (SymmetricPowerStalk.iso_hom_germ_tprod (koszulHolomorphicRational X) x a U hx f)
    (ExteriorPowerStalk.iso_hom_germ_wedge (koszulDivisorialRational D) x q U hx y)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.koszulTermStalkIso
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.koszulTermStalkIso_hom_germ
