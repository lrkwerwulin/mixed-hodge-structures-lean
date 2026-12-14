import CodexAIGCPetersSteenbrinkCh04Sec02Residue

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
namespace CodexAIGC.EmptyBoundaryLogarithmic
open MixedHodge MixedHodge.PetersSteenbrink.Ch04
open MixedHodge.NativeModuleSheaves

theorem complement_top {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (h : D.count=0) :
    D.openComplement = ⊤ := by
  letI : IsEmpty (Fin D.count) := by rw [h]; infer_instance
  ext x
  simp [SimpleNormalCrossingDivisor.openComplement,SimpleNormalCrossingDivisor.support]

private theorem restriction_bijective (X : AnalyticManifold) {A B : Set X.space}
    (h : B ⊆ A) (he : B=A) (p : ℕ) : Function.Bijective (formRestrict X h p) := by
  classical
  subst B
  have hid : formRestrict X h p = LinearMap.id := by
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext e z
    change (if z ∈ chartDomain X A e then a.val e z else 0) = a.val e z
    by_cases hz : z ∈ chartDomain X A e
    · rw [if_pos hz]
    · exact (if_neg hz).trans (a.property.1.1 e z hz).symm
  rw [hid]
  exact Function.bijective_id

theorem sections_bijective {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (h : D.count=0)
    (V : Opens X.space) (p : ℕ) : Function.Bijective (ordinaryToLogSections D V p) := by
  have he : ((V ⊓ D.openComplement : Opens X.space) : Set X.space) = (V : Set X.space) := by
    rw [complement_top D h]
    simp
  have hb := restriction_bijective X
    (show (((V ⊓ D.openComplement : Opens X.space) : Set X.space)) ⊆ (V : Set X.space) from Set.inter_subset_left) he p
  constructor
  · intro a b hab
    exact hb.injective (congrArg Subtype.val hab)
  · intro a
    obtain ⟨b,hb⟩ := hb.surjective a.val
    exact ⟨b,Subtype.ext hb⟩

private theorem map_iso {A B : Type*} [Category A] [Category B] (F : A ⥤ B)
    {C D : A} (u : C ⟶ D) (h : IsIso u) : IsIso (F.map u) := by
  letI := h
  infer_instance

private theorem components_iso {A : Type*} [Category A] [HasZeroMorphisms A]
    {ι : Type*} {c : ComplexShape ι} {C D : HomologicalComplex A c}
    (u : C ⟶ D) (h : ∀ i, IsIso (u.f i)) : IsIso u := by
  letI := h
  exact HomologicalComplex.Hom.isIso_of_components u

private theorem apps_iso {A B : Type*} [Category A] [Category B] {F G : A ⥤ B}
    (u : F ⟶ G) (h : ∀ i, IsIso (u.app i)) : IsIso u := by
  letI := h
  exact NatIso.isIso_of_isIso_app u

theorem isIso {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (h : D.count=0) :
    IsIso (ordinaryToLog D) := by
  unfold ordinaryToLog
  apply map_iso
  apply components_iso
  intro p
  apply map_iso
  apply apps_iso
  intro V
  exact (ConcreteCategory.isIso_iff_bijective _).mpr (sections_bijective D h V.unop p)

end CodexAIGC.EmptyBoundaryLogarithmic
