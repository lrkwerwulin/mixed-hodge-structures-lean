import CodexAIGCNativeModuleSheafResolutions
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.CategoryTheory.Sites.LeftExact

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.ProperBaseChange

variable {X : TopCat.{0}} {R : Type} [CommRing R]

private abbrev freeYoneda (R : Type) [CommRing R] (U : Opens X) :
    X.Presheaf (ModuleCat.{0} R) := yoneda.obj U ⋙ ModuleCat.free R

private def sectionHom (I : X.Sheaf (ModuleCat.{0} R)) (U : Opens X) (s : I.obj.obj (op U)) :
    freeYoneda R U ⟶ I.obj where
  app W := ModuleCat.freeDesc (TypeCat.ofHom (fun i : W.unop ⟶ U => I.obj.map i.op s))
  naturality := by
    intro W Z j
    apply ModuleCat.free_hom_ext
    intro k
    let tW : (yoneda.obj U).obj W ⟶ I.obj.obj W :=
      TypeCat.ofHom (fun i : W.unop ⟶ U => I.obj.map i.op s)
    let tZ : (yoneda.obj U).obj Z ⟶ I.obj.obj Z :=
      TypeCat.ofHom (fun i : Z.unop ⟶ U => I.obj.map i.op s)
    change (ModuleCat.freeDesc tZ) (((ModuleCat.free R).map ((yoneda.obj U).map j))
      (ModuleCat.freeMk k)) = I.obj.map j ((ModuleCat.freeDesc tW) (ModuleCat.freeMk k))
    calc
      _ = ModuleCat.freeDesc tZ (ModuleCat.freeMk (((yoneda.obj U).map j) k)) :=
        congrArg (ModuleCat.freeDesc tZ).hom (ModuleCat.free_map_apply (R := R) ((yoneda.obj U).map j) k)
      _ = I.obj.map (j.unop ≫ k).op s := ModuleCat.freeDesc_apply tZ _
      _ = I.obj.map j (I.obj.map k.op s) := by
        have he : (j.unop ≫ k).op = k.op ≫ j := Subsingleton.elim _ _
        exact ConcreteCategory.congr_hom
          ((congrArg I.obj.map he).trans (I.obj.map_comp k.op j)) s
      _ = _ := congrArg (I.obj.map j).hom (ModuleCat.freeDesc_apply tW k).symm

private theorem mono_freeYoneda {U V : Opens X} (i : U ⟶ V) :
    Mono (Functor.whiskerRight (yoneda.map i) (ModuleCat.free R)) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro W
  apply (ModuleCat.mono_iff_injective _).2
  let f : (W.unop ⟶ U) → (W.unop ⟶ V) := fun j => j ≫ i
  have hf : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
  intro a b hab
  change Finsupp.mapDomain f a = Finsupp.mapDomain f b at hab
  exact Finsupp.mapDomain_injective hf hab

/-- An injective module sheaf has surjective restrictions between any two opens.
The test object representing sections is the sheafification of the free
module on the representable presheaf of an open set. -/
theorem injective_restriction_surjective (I : X.Sheaf (ModuleCat.{0} R)) [Injective I]
    {U V : Opens X} (i : U ⟶ V) : Function.Surjective (I.obj.map i.op) := by
  intro s
  let J := Opens.grothendieckTopology X
  let L := presheafToSheaf J (ModuleCat R)
  let E := sheafificationAdjunction J (ModuleCat R)
  let m := Functor.whiskerRight (yoneda.map i) (ModuleCat.free R)
  letI : Mono m := mono_freeYoneda i
  let s' := (E.homEquiv (freeYoneda R U) I).symm (sectionHom I U s)
  let t' := Injective.factorThru s' (L.map m)
  have ht' : L.map m ≫ t' = s' := Injective.comp_factorThru _ _
  let t := (E.homEquiv (freeYoneda R V) I) t'
  have h : m ≫ t = sectionHom I U s := by
    have h' := E.homEquiv_naturality_left m t'
    rw [ht', Equiv.apply_symm_apply] at h'
    exact h'.symm
  refine ⟨t.app (op V) (ModuleCat.freeMk (𝟙 V)), ?_⟩
  have ha := ConcreteCategory.congr_hom (NatTrans.congr_app h (op U))
    (ModuleCat.freeMk (𝟙 U))
  have hn := ConcreteCategory.congr_hom (t.naturality i.op) (ModuleCat.freeMk (𝟙 V))
  change ((ModuleCat.free R).map ((yoneda.obj V).map i.op) ≫ t.app (op U))
    (ModuleCat.freeMk (𝟙 V)) = (t.app (op V) ≫ I.obj.map i.op) (ModuleCat.freeMk (𝟙 V)) at hn
  simp only [ConcreteCategory.comp_apply, ModuleCat.free_map_apply] at hn
  change ((ModuleCat.free R).map ((yoneda.map i).app (op U)) ≫ t.app (op U))
    (ModuleCat.freeMk (𝟙 U)) =
      ModuleCat.freeDesc (TypeCat.ofHom (fun j : U ⟶ U => I.obj.map j.op s))
        (ModuleCat.freeMk (𝟙 U)) at ha
  simp only [ConcreteCategory.comp_apply, ModuleCat.free_map_apply, ModuleCat.freeDesc_apply] at ha
  have hl : t.app (op U) (ModuleCat.freeMk i) = s := by
    change t.app (op U) (ModuleCat.freeMk (𝟙 U ≫ i)) = I.obj.map (𝟙 U).op s at ha
    simpa only [Category.id_comp, op_id, I.obj.map_id, ConcreteCategory.id_apply] using ha
  have hr : t.app (op U) (ModuleCat.freeMk i) =
      I.obj.map i.op (t.app (op V) (ModuleCat.freeMk (𝟙 V))) := by
    change t.app (op U) (ModuleCat.freeMk (i ≫ 𝟙 V)) = _ at hn
    exact (congrArg (fun j : U ⟶ V => t.app (op U) (ModuleCat.freeMk j))
      (Category.comp_id i)).symm.trans hn
  exact hr.symm.trans hl

theorem isFlasque_of_injective (I : X.Sheaf (ModuleCat.{0} R)) [Injective I] :
    I.IsFlasque where
  epi i :=
    (ModuleCat.epi_iff_surjective _).2 (injective_restriction_surjective I i.unop)

#print axioms injective_restriction_surjective
#print axioms isFlasque_of_injective

end CodexAIGC.ProperBaseChange
