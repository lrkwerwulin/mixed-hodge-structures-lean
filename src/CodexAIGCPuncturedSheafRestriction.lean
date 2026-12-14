import CodexAIGCPuncturedFormGluing
import CodexAIGCOpenSheafUnitCriterion

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace CodexAIGC.PuncturedSheafRestriction
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves

private theorem form_restriction_bijective (X : AnalyticManifold) {A B : Set X.space}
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

theorem raw_isIso {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ)
    {W V : Opens X.space} (u : W ⟶ V)
    (he : (W : Set X.space) ∩ D.openComplement = (V : Set X.space) ∩ D.openComplement) :
    IsIso ((puncturedFormPresheaf D p).map u.op) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact form_restriction_bijective X
    (Set.inter_subset_inter_left _ (leOfHom u)) he p

theorem restriction_isIso {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ)
    {W V : Opens X.space} (u : W ⟶ V)
    (he : (W : Set X.space) ∩ D.openComplement = (V : Set X.space) ∩ D.openComplement) :
    IsIso ((puncturedFormSheaf D p).obj.map u.op) := by
  let P := puncturedFormPresheaf D p
  let A := puncturedFormSheaf D p
  let η : P ⟶ A.obj :=
    (sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).unit.app P
  letI : IsIso η := isIso_toSheafify _ (PuncturedFormGluing.isSheaf X D p)
  letI : IsIso (P.map u.op) := raw_isIso D p u he
  have hc : P.map u.op ≫ η.app (op W) = η.app (op V) ≫ A.obj.map u.op := η.naturality u.op
  letI : IsIso (η.app (op V) ≫ A.obj.map u.op) := by
    rw [← hc]
    infer_instance
  exact IsIso.of_isIso_comp_left (η.app (op V)) (A.obj.map u.op)

theorem unit_isIso {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℂ) D.inclusion).unit.app
      (puncturedFormSheaf D p)) := by
  apply OpenSheafUnitCriterion.isIso ℂ D.openComplement (puncturedFormSheaf D p)
  intro V
  apply restriction_isIso D p (D.openComplement.isOpenEmbedding.isOpenMap.adjunction.counit.app V)
  ext x
  change (x ∈ (Subtype.val '' {y : D.openComplement | y.val ∈ V}) ∧ x ∈ D.openComplement) ↔
    (x ∈ V ∧ x ∈ D.openComplement)
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hO⟩
    exact ⟨hy,hO⟩
  · rintro ⟨hV,hO⟩
    exact ⟨⟨⟨x,hO⟩,hV,rfl⟩,hO⟩

end CodexAIGC.PuncturedSheafRestriction
