import CodexAIGCNativeModuleSheafResolutions
import Mathlib.Topology.Sheaves.Functors
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace CodexAIGC.OpenRestrictionInjective
variable (R : Type) [CommRing R] {S : TopCat} (O : Opens S)

theorem lan_preserves_monomorphisms :
    (O.isOpenEmbedding.functor.op.lan (H := ModuleCat.{0} R)).PreservesMonomorphisms := by
  let G := O.isOpenEmbedding.functor
  let L := G.op.lan (H := ModuleCat.{0} R)
  letI : Mono O.inclusion' := (TopCat.mono_iff_injective _).2 Subtype.val_injective
  letI : G.Full := by dsimp [G]; infer_instance
  letI : G.Faithful := by dsimp [G]; infer_instance
  refine ⟨?_⟩
  intro P Q u hu
  letI := hu
  apply (NatTrans.mono_iff_mono_app _).2
  intro V
  by_cases hV : V.unop ≤ O
  · let U := (Opens.map O.inclusion').obj V.unop
    have he : G.obj U = V.unop := by
      change O.isOpenEmbedding.functor.obj ((Opens.map O.inclusion').obj V.unop) = _
      rw [Opens.functor_map_eq_inf,inf_eq_left.mpr hV]
    have hm : Mono ((L.map u).app (G.op.obj (op U))) := by
      let a := (G.op.lanUnit.app P).app (op U)
      let b := (G.op.lanUnit.app Q).app (op U)
      have hn : a ≫ (L.map u).app (G.op.obj (op U)) = u.app (op U) ≫ b :=
        (NatTrans.congr_app (G.op.lanUnit.naturality u) (op U)).symm
      letI : IsIso a := by dsimp [a]; infer_instance
      letI : IsIso b := by dsimp [b]; infer_instance
      haveI : Mono (a ≫ (L.map u).app (G.op.obj (op U))) := by rw [hn]; infer_instance
      have heq : (L.map u).app (G.op.obj (op U)) = inv a ≫ u.app (op U) ≫ b := by
        calc
          _ = inv a ≫ (a ≫ (L.map u).app (G.op.obj (op U))) := by simp
          _ = _ := by rw [hn]
      rw [heq]
      infer_instance
    have he' : G.op.obj (op U) = V := congrArg op he
    rw [he'] at hm
    exact hm
  · letI : IsEmpty (CostructuredArrow G.op V) := ⟨fun A => by
      apply hV
      have h : V.unop ≤ G.obj A.left.unop := leOfHom A.hom.unop
      intro x hx
      obtain ⟨y,hy,he⟩ := h hx
      exact he ▸ y.property⟩
    let D := CostructuredArrow.proj G.op V ⋙ P
    have hz : IsZero (colimit D) :=
      ((isColimitEquivIsInitialOfIsEmpty (ModuleCat R) (colimit.cocone D)) (colimit.isColimit D)).isZero
    have hz' : IsZero ((L.obj P).obj V) :=
      hz.of_iso (G.op.leftKanExtensionObjIsoColimit P V)
    exact mono_of_source_iso_zero _ hz'.isoZero

theorem pullback_injective (A : TopCat.Sheaf (ModuleCat.{0} R) S) [Injective A] :
    Injective ((TopCat.Sheaf.pullback (ModuleCat R) O.inclusion').obj A) := by
  let G := O.isOpenEmbedding.functor
  let J := Opens.grothendieckTopology (TopCat.of O)
  let K := Opens.grothendieckTopology S
  letI : G.IsContinuous J K := O.isOpenEmbedding.functor_isContinuous
  let C := Functor.sheafPullbackConstruction.sheafPullback G (ModuleCat R) J K
  let E := G.sheafPullback (ModuleCat R) J K
  letI : G.op.lan.PreservesMonomorphisms := lan_preserves_monomorphisms R O
  letI : C.PreservesMonomorphisms := by
    dsimp [C,Functor.sheafPullbackConstruction.sheafPullback]
    infer_instance
  let e : E ≅ C := Functor.sheafPullbackConstruction.sheafPullbackIso G (ModuleCat R) J K
  letI : E.PreservesMonomorphisms := by
    refine ⟨?_⟩
    intro P Q u hu
    letI := hu
    haveI : Mono (E.map u ≫ e.hom.app Q) := by
      rw [e.hom.naturality u]
      infer_instance
    exact mono_of_mono_fac (show E.map u ≫ e.hom.app Q = E.map u ≫ e.hom.app Q from rfl)
  have hi := (G.sheafAdjunctionContinuous (ModuleCat R) J K).map_injective A inferInstance
  exact Injective.of_iso ((O.isOpenEmbedding.sheafPullbackIso (ModuleCat R)).symm.app A) hi

end CodexAIGC.OpenRestrictionInjective
