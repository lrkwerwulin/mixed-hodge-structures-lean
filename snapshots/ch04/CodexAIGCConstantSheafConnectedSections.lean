import CodexAIGCCoefficientContinuousCore
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Topology.LocallyConstant.Basic

/-! Constants are characterized by their values in the actual stalks. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology

namespace CodexAIGC.ConstantSheafConnectedSections
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open CoefficientContinuousCore TopCat.Presheaf
attribute [local implicit_reducible] TopCat.Presheaf.stalk TopCat.Presheaf.stalkFunctor

variable (R : Type) [CommRing R]

def generator (T : TopCat) (x : T) (U : Opens T) (hx : x ∈ U) :
    ModuleCat.of R R ⟶ TopCat.Presheaf.stalk (constantSheaf R T).obj x :=
  (constantSectionUnit R T).app (op U) ≫ TopCat.Presheaf.germ (constantSheaf R T).obj U x hx

theorem generator_iso (T : TopCat) (x : T) (U : Opens T) (hx : x ∈ U) :
    IsIso (generator R T x U hx) := by
  let P : TopCat.Presheaf (ModuleCat R) T :=
    (Functor.const (Opens T)ᵒᵖ).obj (ModuleCat.of R R)
  let D := (OpenNhds.inclusion x).op ⋙ P
  let c : Cocone D := { pt := ModuleCat.of R R, ι := {
    app := fun _ => 𝟙 _, naturality := by intros; rfl } }
  let hc : IsColimit c := {
    desc := fun q => q.ι.app (op (⊤ : OpenNhds x))
    fac := by
      intro q j
      have h := q.ι.naturality (homOfLE (show j.unop ≤ (⊤ : OpenNhds x) from le_top)).op
      change 𝟙 (ModuleCat.of R R) ≫ q.ι.app j = q.ι.app (op (⊤ : OpenNhds x)) ≫ 𝟙 q.pt at h
      change (𝟙 (ModuleCat.of R R)) ≫ q.ι.app (op (⊤ : OpenNhds x)) = q.ι.app j
      simpa using h.symm
    uniq := by
      intro q v hv
      have h := hv (op (⊤ : OpenNhds x))
      change 𝟙 (ModuleCat.of R R) ≫ v = q.ι.app (op (⊤ : OpenNhds x)) at h
      simpa using h }
  let e : P.stalk x ≅ ModuleCat.of R R :=
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit D) hc
  have he : P.germ U x hx ≫ e.hom = 𝟙 _ :=
    IsColimit.comp_coconePointUniqueUpToIso_hom _ _ (op (⟨U, hx⟩ : OpenNhds x))
  have hg : P.germ U x hx = e.inv := (cancel_mono e.hom).1 (he.trans e.inv_hom_id.symm)
  let F := stalkFunctor (ModuleCat R) x
  let η := constantSectionUnit R T
  letI : IsIso (F.map η) :=
    stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat R) P
  have hunit : generator R T x U hx = P.germ U x hx ≫ F.map η :=
    (stalkFunctor_map_germ U x hx η).symm
  rw [hunit, hg]
  infer_instance

abbrev constantSection (T : TopCat) (U : Opens T) :
    ModuleCat.of R R ⟶ (constantSheaf R T).obj.obj (op U) :=
  (constantSectionUnit R T).app (op U)

theorem restriction (T : TopCat) {U W : Opens T} (h : W ≤ U) (r : R) :
    (constantSheaf R T).obj.map (homOfLE h).op (constantSection R T U r) =
      constantSection R T W r := by
  have hn := ConcreteCategory.congr_hom ((constantSectionUnit R T).naturality (homOfLE h).op) r
  exact hn.symm

theorem constantSection_injective (T : TopCat) (U : Opens T) (hU : (U : Set T).Nonempty) :
    Function.Injective (constantSection R T U) := by
  obtain ⟨x, hx⟩ := hU
  letI := generator_iso R T x U hx
  intro a b hab
  apply (ConcreteCategory.bijective_of_isIso (generator R T x U hx)).1
  exact congrArg (TopCat.Presheaf.germ (constantSheaf R T).obj U x hx) hab

theorem constantSection_surjective (T : TopCat) (U : Opens T) (hU : IsConnected (U : Set T)) :
    Function.Surjective (constantSection R T U) := by
  classical
  let C := constantSheaf R T
  let F : TopCat.Presheaf (ModuleCat R) T := C.obj
  intro s
  have g (y : U) : Function.Bijective (generator R T y.val U y.property) := by
    letI := generator_iso R T y.val U y.property
    exact ConcreteCategory.bijective_of_isIso _
  choose c hc using fun y : U => (g y).2 (F.germ U y.val y.property s)
  have hcLoc : IsLocallyConstant c := by
    apply (IsLocallyConstant.iff_exists_open c).2
    intro y
    have he : F.germ U y.val y.property s =
        F.germ U y.val y.property (constantSection R T U (c y)) := (hc y).symm
    obtain ⟨W, hyW, i, j, hj⟩ := F.germ_eq y.val y.property y.property _ _ he
    refine ⟨Subtype.val ⁻¹' (W : Set T), W.isOpen.preimage continuous_subtype_val, hyW, ?_⟩
    intro z hz
    apply (g z).1
    have heq := congrArg (F.germ W z.val hz) hj
    rw [F.germ_res_apply i z.val hz s,
      F.germ_res_apply j z.val hz (constantSection R T U (c y))] at heq
    exact (hc z).trans heq
  letI : ConnectedSpace U := isConnected_iff_connectedSpace.mp hU
  obtain ⟨y, hy⟩ := hU.nonempty
  let r := c ⟨y, hy⟩
  refine ⟨r, ?_⟩
  apply TopCat.Presheaf.section_ext C U
  intro x hx
  have he : c ⟨x, hx⟩ = r := hcLoc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩
  have hcx := hc ⟨x, hx⟩
  rw [he] at hcx
  exact hcx

end CodexAIGC.ConstantSheafConnectedSections
