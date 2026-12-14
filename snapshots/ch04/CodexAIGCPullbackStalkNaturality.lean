import CodexAIGCSheafPullbackStalk
import CodexAIGCSheafFilteredQuasiIsoDetection
import CodexAIGCInverseImageHomology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex

namespace CodexAIGC.PullbackStalkNaturality

open MixedHodge MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open SheafFilteredQuasiIsoDetection MixedHodge.NativeSheafFilteredComplexData

variable (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)

theorem inv_naturality (s : S) {A B : ModuleSheaf R T} (u : A ⟶ B) :
    (SheafPullbackStalk.iso R f A s).inv ≫
      (stalk R S s).map ((TopCat.Sheaf.pullback (ModuleCat R) f).map u) =
    (stalk R T (f s)).map u ≫ (SheafPullbackStalk.iso R f B s).inv := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f
  let F := TopCat.Sheaf.pullback (ModuleCat R) f
  let K := TopCat.Presheaf.stalkFunctor (ModuleCat R) (f s)
  let L := TopCat.Presheaf.stalkFunctor (ModuleCat R) s
  let E (C : ModuleSheaf R T) := SheafPullbackStalk.iso R f C s
  change (E A).inv ≫ L.map (F.map u).hom = K.map u.hom ≫ (E B).inv
  apply TopCat.Presheaf.stalk_hom_ext A.obj
  intro V hv
  let U := Opens.comap f.hom V
  have hs : s ∈ U := hv
  have hg (C : ModuleSheaf R T) :
      TopCat.Presheaf.germ C.obj V (f s) hv ≫ (E C).inv =
        (adj.unit.app C).hom.app (op V) ≫ TopCat.Presheaf.germ (F.obj C).obj U s hs := by
    exact (Iso.comp_inv_eq (E C)).2 (by
      rw [Category.assoc]
      exact (SheafPullbackStalk.germ_normalized R f C s V hv).symm)
  have hu :
      u.hom.app (op V) ≫ (adj.unit.app B).hom.app (op V) =
        (adj.unit.app A).hom.app (op V) ≫ (F.map u).hom.app (op U) :=
    NatTrans.congr_app (congrArg (fun v => v.hom) (adj.unit.naturality u)) (op V)
  calc
    _ = ((adj.unit.app A).hom.app (op V) ≫ TopCat.Presheaf.germ (F.obj A).obj U s hs) ≫ L.map (F.map u).hom := by
      rw [← Category.assoc, hg A]
    _ = ((adj.unit.app A).hom.app (op V) ≫ (F.map u).hom.app (op U)) ≫
        TopCat.Presheaf.germ (F.obj B).obj U s hs := by
      rw [Category.assoc, TopCat.Presheaf.stalkFunctor_map_germ, ← Category.assoc]
    _ = _ := by
      rw [← hu, Category.assoc, ← hg B, ← Category.assoc,
        ← TopCat.Presheaf.stalkFunctor_map_germ, Category.assoc]

theorem quasiIso_inverseImage_of_stalks {A B : CochainComplex (ModuleSheaf R T) ℤ}
    (u : A ⟶ B) (h : ∀ (s : S) (n : ℤ), IsIso ((stalk R T (f s)).map (homologyMap u n))) :
    QuasiIso (inverseImageComplexMap R f u) := by
  let F := TopCat.Sheaf.pullback (ModuleCat R) f
  letI : F.IsLeftAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isLeftAdjoint
  letI : PreservesFiniteLimits F := by
    dsimp [F, TopCat.Sheaf.pullback]
    apply Functor.sheafPullbackConstruction.preservesFiniteLimits
  letI : F.Additive := Functor.additive_of_preserves_binary_products F
  letI : F.PreservesHomology := inferInstance
  let G := F.mapHomologicalComplex (.up ℤ)
  have hG : QuasiIso (G.map u) := by
    apply (quasiIso_iff (G.map u)).2
    intro n
    apply (quasiIsoAt_iff_isIso_homologyMap (G.map u) n).2
    apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso (homologyMap (G.map u) n)).2
    intro s
    let L := stalk R S s
    let K := stalk R T (f s)
    let a := SheafPullbackStalk.iso R f (A.homology n) s
    let b := SheafPullbackStalk.iso R f (B.homology n) s
    let eA := mappedCohomologyIso F A n
    let eB := mappedCohomologyIso F B n
    letI := h s n
    have square := inv_naturality R f s (homologyMap u n)
    have hm : L.map (F.map (homologyMap u n)) = a.hom ≫ K.map (homologyMap u n) ≫ b.inv := by
      apply (cancel_epi a.inv).1
      simpa only [Iso.inv_hom_id_assoc] using square
    have hn : homologyMap (G.map u) n =
        eA.hom ≫ F.map (homologyMap u n) ≫ eB.inv := by
      apply (cancel_mono eB.hom).1
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
        mappedCohomologyIso_naturality F u n
    change IsIso (L.map (homologyMap (G.map u) n))
    rw [hn, Functor.map_comp, Functor.map_comp, hm]
    infer_instance
  have he : inverseImageComplexMap R f u =
      (InverseImageHomology.complexIso R f A).hom ≫ G.map u ≫ (InverseImageHomology.complexIso R f B).inv := by
    apply HomologicalComplex.hom_ext
    intro n
    change F.map (u.f n) = 𝟙 _ ≫ F.map (u.f n) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  letI := hG
  rw [he]
  infer_instance

#print axioms inv_naturality
#print axioms quasiIso_inverseImage_of_stalks

end CodexAIGC.PullbackStalkNaturality
