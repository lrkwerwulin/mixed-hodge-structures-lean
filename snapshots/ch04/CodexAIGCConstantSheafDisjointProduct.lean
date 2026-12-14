import CodexAIGCCoefficientContinuousCore
import CodexAIGCModuleSheafProductDecomposition
import CodexAIGCModuleSheafOpenPieces
import Mathlib.Topology.Sheaves.Sheafify

/-! The canonical constant-sheaf unit identifies a space covered by disjoint
open subspaces with the product of the constants supported on those subspaces.
The sheaf decomposition is the AxiomMath/Stacks disjoint-open-cover argument. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology

namespace CodexAIGC.ConstantSheafDisjointProduct
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open CoefficientContinuousCore TopCat.Presheaf
attribute [local implicit_reducible] TopCat.Presheaf.stalk TopCat.Presheaf.stalkFunctor

variable (R : Type) [CommRing R]

private def generator (T : TopCat) (x : T) (U : Opens T) (hx : x ∈ U) :
    ModuleCat.of R R ⟶ TopCat.Presheaf.stalk (constantSheaf R T).obj x :=
  (constantSectionUnit R T).app (op U) ≫ TopCat.Presheaf.germ (constantSheaf R T).obj U x hx

private theorem generator_iso (T : TopCat) (x : T) (U : Opens T) (hx : x ∈ U) :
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

private theorem unit_stalk_iso {S T : TopCat} (f : S ⟶ T) (hf : IsInducing f.hom) (x : S) :
    IsIso ((stalkFunctor (ModuleCat R) (f.hom x)).map (sheafUnit R f).hom) := by
  let B := constantSheaf R S
  let η := sheafUnit R f
  let φ := (stalkFunctor (ModuleCat R) (f.hom x)).map η.hom
  let β := stalkPushforward (ModuleCat R) f B.obj x
  let U : Opens T := ⊤
  let V := Opens.comap f.hom U
  have hxU : f.hom x ∈ U := by simp [U]
  have hxV : x ∈ V := hxU
  let g := generator R T (f.hom x) U hxU
  let h := generator R S x V hxV
  letI : IsIso g := generator_iso R T _ _ _
  letI : IsIso h := generator_iso R S _ _ _
  letI : IsIso β := stalkPushforward.stalkPushforward_iso_of_isInducing (C := ModuleCat R) hf B.obj x
  have hh : g ≫ φ ≫ β = h := by
    change ((constantSectionUnit R T).app (op U) ≫
        TopCat.Presheaf.germ (constantSheaf R T).obj U (f.hom x) hxU) ≫
        φ ≫ β = _
    rw [Category.assoc, stalkFunctor_map_germ_assoc]
    change (constantSectionUnit R T).app (op U) ≫ η.hom.app (op U) ≫
      ((TopCat.Presheaf.pushforward (ModuleCat R) f).obj B.obj).germ U (f x) hxU ≫
        stalkPushforward (ModuleCat R) f B.obj x = h
    rw [stalkPushforward_germ]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact congrArg (TopCat.Presheaf.germ B.obj V x hxV) (sheafUnit_section R f U a)
  have he : φ = inv g ≫ h ≫ inv β := by
    rw [← hh]
    simp
  change IsIso φ
  rw [he]
  infer_instance

/-- The component morphisms of this product are the actual pullback units of
constant sheaves, including the maps on the empty open. -/
theorem unit_product_iso {T : TopCat} {ι : Type} [Finite ι] {S : ι → TopCat}
    (f : ∀ i, S i ⟶ T) (U : ι → Opens T) (hf : ∀ i, IsInducing (f i).hom)
    (hr : ∀ i, Set.range (f i).hom = (U i : Set T))
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (hc : (⨆ i, U i) = ⊤) :
    IsIso (Pi.lift (fun i => sheafUnit R (f i))) := by
  let G := fun i => (TopCat.Sheaf.pushforward (ModuleCat R) (f i)).obj (constantSheaf R (S i))
  refine ModuleSheafProductDecomposition.clopen_iso R (constantSheaf R T) U hd hc G
    (fun i => sheafUnit R (f i)) ?_ ?_
  · intro i W
    change Function.Bijective ((constantSheaf R (S i)).obj.map
      ((Opens.map (f i)).map (homOfLE (inf_le_left : W ⊓ U i ≤ W))).op)
    apply ModuleSheafOpenPieces.restriction_bijective_of_eq
    ext x
    change ((f i).hom x ∈ W ∧ (f i).hom x ∈ U i) ↔ (f i).hom x ∈ W
    have hx : (f i).hom x ∈ U i := by
      change (f i).hom x ∈ (U i : Set T)
      rw [← hr i]
      exact Set.mem_range_self x
    simp [hx]
  · intro i W hW
    letI (x : W) : IsIso ((stalkFunctor (ModuleCat R) x.val).map (sheafUnit R (f i)).hom) := by
      have hx : x.val ∈ Set.range (f i).hom := by rw [hr i]; exact hW x.property
      obtain ⟨y, hy⟩ := hx
      rw [← hy]
      exact unit_stalk_iso R (f i) (hf i) y
    letI := app_isIso_of_stalkFunctor_map_iso (sheafUnit R (f i)) W
    exact ConcreteCategory.bijective_of_isIso _

end CodexAIGC.ConstantSheafDisjointProduct
