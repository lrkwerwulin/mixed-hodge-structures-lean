import CodexAIGCKoszulCohomologyDefinitions
import Mathlib.Topology.Sheaves.Sheafify

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.ConstantModuleStalkNormalization
open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04

/-- The same actual native constant module sheaf, without the later chapter import. -/
def constantModuleSheaf (R : Type) [CommRing R] (T : TopCat) (M : ModuleCat R) :
    ModuleSheaf R T :=
  (CategoryTheory.constantSheaf (Opens.grothendieckTopology T) (ModuleCat R)).obj M

def constantModuleSectionUnit (R : Type) [CommRing R] (T : TopCat) (M : ModuleCat R) :
    (Functor.const (Opens T)ᵒᵖ).obj M ⟶ (constantModuleSheaf R T M).obj :=
  (sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat R)).unit.app _

theorem exists_constantModuleStalkIso (R : Type) [CommRing R] (T : TopCat)
    (M : ModuleCat R) (s : T) :
    ∃! e : moduleSheafStalk R (constantModuleSheaf R T M) s ≅ M,
      ∀ (V : Opens T) (hs : s ∈ V) (a : M),
        e.hom ((TopCat.Presheaf.germ (constantModuleSheaf R T M).obj V s hs).hom
          (((constantModuleSectionUnit R T M).app (op V)).hom a))=a := by
  let P : TopCat.Presheaf (ModuleCat R) T := (Functor.const (Opens T)ᵒᵖ).obj M
  let D := (OpenNhds.inclusion s).op ⋙ P
  let c : Cocone D :=
    { pt := M
      ι := { app := fun _ => 𝟙 M, naturality := by intros; rfl } }
  let hc : IsColimit c :=
    { desc := fun q => q.ι.app (op (⊤ : OpenNhds s))
      fac := by
        intro q j
        have h := q.ι.naturality (homOfLE (show j.unop ≤ (⊤ : OpenNhds s) from le_top)).op
        change 𝟙 M ≫ q.ι.app j = q.ι.app (op (⊤ : OpenNhds s)) ≫ 𝟙 q.pt at h
        change 𝟙 M ≫ q.ι.app (op (⊤ : OpenNhds s)) = q.ι.app j
        exact (Category.id_comp (q.ι.app (op (⊤ : OpenNhds s)))).trans
          ((Category.comp_id (q.ι.app (op (⊤ : OpenNhds s)))).symm.trans
            (h.symm.trans (Category.id_comp (q.ι.app j))))
      uniq := by
        intro q v hv
        have h := hv (op (⊤ : OpenNhds s))
        change 𝟙 M ≫ v = q.ι.app (op (⊤ : OpenNhds s)) at h
        exact (Category.id_comp v).symm.trans h }
  let e0 : P.stalk s ≅ M := IsColimit.coconePointUniqueUpToIso (colimit.isColimit D) hc
  have he0 (V : Opens T) (hs : s ∈ V) : P.germ V s hs ≫ e0.hom = 𝟙 M :=
    IsColimit.comp_coconePointUniqueUpToIso_hom _ _ (op (⟨V, hs⟩ : OpenNhds s))
  let η := constantModuleSectionUnit R T M
  let F := TopCat.Presheaf.stalkFunctor (ModuleCat R) s
  letI : IsIso (F.map η) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso s (ModuleCat R) P
  let e : moduleSheafStalk R (constantModuleSheaf R T M) s ≅ M := (asIso (F.map η)).symm ≪≫ e0
  have he (V : Opens T) (hs : s ∈ V) :
      η.app (op V) ≫ (TopCat.Presheaf.germ (constantModuleSheaf R T M).obj V s hs) ≫ e.hom = 𝟙 M := by
    rw [← Category.assoc, ← TopCat.Presheaf.stalkFunctor_map_germ]
    have hcancel : F.map η ≫ e.hom = e0.hom := by
      change F.map η ≫ (inv (F.map η) ≫ e0.hom) = e0.hom
      exact IsIso.hom_inv_id_assoc _ _
    exact (Category.assoc (P.germ V s hs) (F.map η) e.hom).trans
      ((congrArg (fun u => P.germ V s hs ≫ u) hcancel).trans (he0 V hs))
  refine ⟨e, ?_, ?_⟩
  · intro V hs a
    exact ConcreteCategory.congr_hom (he V hs) a
  · intro g hg
    apply Iso.ext
    apply (cancel_epi (F.map η)).1
    apply TopCat.Presheaf.stalk_hom_ext P
    intro V hs
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have hmap := ConcreteCategory.congr_hom
      (TopCat.Presheaf.stalkFunctor_map_germ V s hs η) a
    change g.hom ((F.map η) ((P.germ V s hs) a)) = e.hom ((F.map η) ((P.germ V s hs) a))
    exact (congrArg (fun z => g.hom z) hmap).trans
      ((hg V hs a).trans ((ConcreteCategory.congr_hom (he V hs) a).symm.trans
        (congrArg (fun z => e.hom z) hmap.symm)))

def constantModuleStalkIso (R : Type) [CommRing R] (T : TopCat)
    (M : ModuleCat R) (s : T) :=
  Classical.choose (exists_constantModuleStalkIso R T M s)

end CodexAIGC.ConstantModuleStalkNormalization

#print axioms CodexAIGC.ConstantModuleStalkNormalization.exists_constantModuleStalkIso
#print axioms CodexAIGC.ConstantModuleStalkNormalization.constantModuleStalkIso
