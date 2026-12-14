import CodexAIGCPetersSteenbrinkCh04SheafCohomology
import Mathlib.Topology.Sheaves.Sheafify
import CodexAIGCSheafPullbackStalk

/-! Canonical stalk comparisons fixed on actual germ and sheafification units. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves

def sheafStalkMap (R : Type) [CommRing R] {T : TopCat}
    {A B : ModuleSheaf R T} (u : A ⟶ B) (s : T) :
    moduleSheafStalk R A s ⟶ moduleSheafStalk R B s :=
  (TopCat.Presheaf.stalkFunctor (ModuleCat R) s).map u.hom

theorem exists_pullbackStalkIso (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (A : ModuleSheaf R T) (s : S) :
    ∃! e : moduleSheafStalk R ((TopCat.Sheaf.pullback (ModuleCat R) f).obj A) s ≅
      moduleSheafStalk R A (f s),
      ∀ (V : Opens T) (hs : f s ∈ V) (a : A.obj.obj (op V)),
        e.hom
          ((TopCat.Presheaf.germ
            ((TopCat.Sheaf.pullback (ModuleCat R) f).obj A).obj
            (Opens.comap f.hom V) s (by change f s ∈ V; exact hs)).hom
              ((((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).unit.app A).hom.app
                (op V)).hom a)) =
          (TopCat.Presheaf.germ A.obj V (f s) hs).hom a := by
  let e := CodexAIGC.SheafPullbackStalk.iso R f A s
  have he (V : Opens T) (hs : f s ∈ V) (a : A.obj.obj (op V)) :
      e.hom
        ((TopCat.Presheaf.germ ((TopCat.Sheaf.pullback (ModuleCat R) f).obj A).obj
          (Opens.comap f.hom V) s hs).hom
            ((((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).unit.app A).hom.app
              (op V)).hom a)) = (TopCat.Presheaf.germ A.obj V (f s) hs).hom a :=
    ConcreteCategory.congr_hom (CodexAIGC.SheafPullbackStalk.germ_normalized R f A s V hs) a
  refine ⟨e, he, ?_⟩
  intro g hg
  apply Iso.ext
  apply (cancel_epi e.inv).1
  apply TopCat.Presheaf.stalk_hom_ext A.obj
  intro V hs
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have hn := CodexAIGC.SheafPullbackStalk.germ_normalized R f A s V hs
  have hi : TopCat.Presheaf.germ A.obj V (f s) hs ≫ e.inv =
      (((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).unit.app A).hom.app (op V)) ≫
        TopCat.Presheaf.germ ((TopCat.Sheaf.pullback (ModuleCat R) f).obj A).obj
          (Opens.comap f.hom V) s hs := by
    apply (Iso.comp_inv_eq e).2
    exact (Category.assoc _ _ _).trans hn |>.symm
  have hia := ConcreteCategory.congr_hom hi a
  change g.hom (e.inv ((TopCat.Presheaf.germ A.obj V (f s) hs).hom a)) =
    e.hom (e.inv ((TopCat.Presheaf.germ A.obj V (f s) hs).hom a))
  exact (congrArg (fun z => g.hom z) hia).trans
    ((hg V hs a).trans ((he V hs a).symm.trans (congrArg (fun z => e.hom z) hia.symm)))

def pullbackStalkIso (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (A : ModuleSheaf R T) (s : S) :=
  Classical.choose (exists_pullbackStalkIso R f A s)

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

theorem comapTopEquality {S T : TopCat} (f : S ⟶ T) :
    Opens.comap f.hom (⊤ : Opens T)=⊤ := by
  ext x
  simp

def globalPullbackRestriction (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (A : ModuleSheaf R T) :
    A.obj.obj (op ⊤) ⟶ ((TopCat.Sheaf.pullback (ModuleCat R) f).obj A).obj.obj (op ⊤) :=
  (((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).unit.app A).hom.app (op ⊤)) ≫
    eqToHom (congrArg
      (fun V : Opens S => ((TopCat.Sheaf.pullback (ModuleCat R) f).obj A).obj.obj (op V))
        (comapTopEquality f))

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
