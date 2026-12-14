import CodexAIGCKoszulOpenStages
import CodexAIGCFilteredColimitStageHomology
import CodexAIGCPullbackStalkNaturality

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex

namespace CodexAIGC.KoszulOpenInfinity

open MixedHodge MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open SheafFilteredQuasiIsoDetection

private theorem isIso_ι_zero_of_iso_stages {A : Type*} [Category* A]
    (F : ℕ ⥤ A) (c : Cocone F) (hc : IsColimit c)
    (h : ∀ n : ℕ, IsIso (F.map (homOfLE (Nat.zero_le n)))) : IsIso (c.ι.app 0) := by
  let l (n : ℕ) := F.map (homOfLE (Nat.zero_le n))
  letI (n : ℕ) : IsIso (l n) := h n
  have hl (p q : ℕ) (v : p ⟶ q) : l p ≫ F.map v = l q := by
    dsimp only [l]
    rw [← F.map_comp]
    congr 1
  have hl0 : l 0 = 𝟙 _ := by
    dsimp only [l]
    rw [show homOfLE (Nat.zero_le 0) = 𝟙 (0 : ℕ) from Subsingleton.elim _ _, F.map_id]
  let d : Cocone F := {
    pt := F.obj 0
    ι := {
      app n := inv (l n)
      naturality p q v := by
        change F.map v ≫ inv (l q) = inv (l p) ≫ 𝟙 _
        apply (cancel_epi (l p)).1
        rw [← Category.assoc, hl p q v, IsIso.hom_inv_id, Category.comp_id, IsIso.hom_inv_id] } }
  have h0 : c.ι.app 0 ≫ hc.desc d = 𝟙 _ := by
    rw [hc.fac]
    change inv (l 0) = _
    apply (cancel_epi (l 0)).1
    rw [IsIso.hom_inv_id, Category.comp_id, hl0]
  have h' : hc.desc d ≫ c.ι.app 0 = 𝟙 _ := by
    apply hc.hom_ext
    intro n
    have w : l n ≫ c.ι.app n = c.ι.app 0 := c.w (homOfLE (Nat.zero_le n))
    rw [← Category.assoc, hc.fac, ← w]
    change inv (l n) ≫ l n ≫ c.ι.app n = c.ι.app n ≫ 𝟙 _
    rw [IsIso.inv_hom_id_assoc, Category.comp_id]
  exact ⟨⟨hc.desc d,h0,h'⟩⟩

private theorem mapped_homology_isIso_iff {X : AnalyticManifold} (x : X.space)
    {A B : CochainComplex (ModuleSheaf ℚ X.space) ℤ} (u : A ⟶ B) (n : ℤ) :
    IsIso (homologyMap ((onComplexes ℚ X.space x).map u) n) ↔
      IsIso ((stalk ℚ X.space x).map (homologyMap u n)) := by
  let G := stalk ℚ X.space x
  let K := onComplexes ℚ X.space x
  let a := mappedCohomologyIso G A n
  let b := mappedCohomologyIso G B n
  have h : homologyMap (K.map u) n ≫ b.hom = a.hom ≫ G.map (homologyMap u n) :=
    mappedCohomologyIso_naturality G u n
  constructor
  · intro h'
    letI := h'
    haveI : IsIso (a.hom ≫ G.map (homologyMap u n)) := by rw [← h]; infer_instance
    exact IsIso.of_isIso_comp_left a.hom (G.map (homologyMap u n))
  · intro h'
    letI := h'
    haveI : IsIso (homologyMap (K.map u) n ≫ b.hom) := by rw [h]; infer_instance
    exact IsIso.of_isIso_comp_right (homologyMap (K.map u) n) b.hom

theorem stage_zero_stalk_isIso {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (x : X.space) (hx : x ∈ D.openComplement) (n : ℤ) :
    IsIso ((stalk ℚ X.space x).map (homologyMap (koszulToInfinity D 0) n)) := by
  let F := koszulDiagram D
  let G := stalk ℚ X.space x
  let K := onComplexes ℚ X.space x
  let H := homologyFunctor (ModuleCat ℚ) (.up ℤ) n
  letI : G.IsLeftAdjoint := instIsLeftAdjointSheafCompPresheafForgetStalkFunctor x
  letI : PreservesColimit F K := FilteredColimitStageHomology.preservesColimit_onComplexes F G
  letI : PreservesColimit (F ⋙ K) H :=
    preservesColimit_of_preserves_colimit_cocone (colimit.isColimit (F ⋙ K))
      (FilteredColimitStageHomology.homologyCoconeIsColimit (F ⋙ K) n)
  let Γ := (F ⋙ K) ⋙ H
  let c : Cocone Γ := H.mapCocone (K.mapCocone (colimit.cocone F))
  have hc : IsColimit c := isColimitOfPreserves H (isColimitOfPreserves K (colimit.isColimit F))
  have hstages (k : ℕ) : IsIso (Γ.map (homOfLE (Nat.zero_le k))) :=
    (mapped_homology_isIso_iff x (F.map (homOfLE (Nat.zero_le k))) n).2
      (KoszulOpenStages.transition_homology_isIso D x hx (homOfLE (Nat.zero_le k)) n)
  exact (mapped_homology_isIso_iff x (koszulToInfinity D 0) n).1
    (isIso_ι_zero_of_iso_stages Γ c hc hstages)

/-- The original inclusion of the zeroth stage becomes a quasi-isomorphism
after restriction to the complement. -/
theorem stage_zero_quasiIso {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    QuasiIso (inverseImageComplexMap ℚ D.inclusion (koszulToInfinity D 0)) :=
  PullbackStalkNaturality.quasiIso_inverseImage_of_stalks ℚ D.inclusion (koszulToInfinity D 0)
    (fun s n => stage_zero_stalk_isIso D s.val s.property n)

#print axioms stage_zero_quasiIso

end CodexAIGC.KoszulOpenInfinity
