import CodexAIGCLogWeightZeroSheaf
import Mathlib.CategoryTheory.Sites.LeftExact

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.LogWeightZeroDegree

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
  MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private def ordinaryTermIso (p : ℕ) :
    (holomorphicDeRham X).X (p : ℤ) ≅ holomorphicFormSheaf X p :=
  (holomorphicDeRhamNat X).extendXIso ComplexShape.embeddingUpNat rfl

private theorem inclusion_mono (p : ℕ) : Mono (logWeightSheafInclusion D p 0) := by
  let F := presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  let j : logWeightPresheaf D p 0 ⟶ logFormPresheaf D p :=
    { app := fun U => ModuleCat.ofHom (logWeightSubmodule D U.unop p 0).subtype
      naturality := by intros; apply ModuleCat.hom_ext; rfl }
  letI : ∀ U, Mono (j.app U) := fun U =>
    (ModuleCat.mono_iff_injective _).2 (fun _ _ h => Subtype.ext h)
  letI : Mono j := NatTrans.mono_of_mono_app j
  exact F.map_mono j

private theorem ordinary_component (p : ℕ) :
    (ordinaryToLog D).f (p : ℤ) ≫ (logarithmicTermIso D p).hom =
      (ordinaryTermIso (X := X) p).hom ≫ LogWeightZeroSheaf.sheafMap D p ≫
        logWeightSheafInclusion D p 0 := by
  unfold ordinaryToLog
  change (extendMap _ ComplexShape.embeddingUpNat).f (p : ℤ) ≫ _ = _
  rw [extendMap_f _ _ (show ComplexShape.embeddingUpNat.f p = (p : ℤ) from rfl)]
  simp only [Category.assoc, logarithmicTermIso, Iso.inv_hom_id, Category.comp_id]
  congr 1
  let F := presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  change F.map _ = F.map (LogWeightZeroSheaf.presheafMap D p) ≫ F.map _
  rw [← F.map_comp]
  congr 1

set_option maxHeartbeats 400000 in
/-- The isomorphism in each nonnegative degree factors the original map
from ordinary forms into the original weight subcomplex. -/
theorem exists_iso (p : ℕ) :
    ∃ e : (holomorphicDeRham X).X (p : ℤ) ≅
        (logWeightSubcomplex D 0 : CochainComplex (ModuleSheaf ℂ X.space) ℤ).X (p : ℤ),
      e.hom ≫ (logWeightSubcomplex D 0).arrow.f (p : ℤ) = (ordinaryToLog D).f (p : ℤ) := by
  let S := logWeightSubcomplex D 0
  let E := HomologicalComplex.eval (ModuleSheaf ℂ X.space) (.up ℤ) (p : ℤ)
  let g := logarithmicTermIso D p
  let i := S.arrow.f (p : ℤ) ≫ g.hom
  let j := logWeightSheafInclusion D p 0
  let a := LogWeightZeroSheaf.sheafMap D p
  letI : Mono (S.arrow.f (p : ℤ)) := inferInstanceAs (Mono (E.map S.arrow))
  letI : Mono i := inferInstanceAs (Mono (S.arrow.f (p : ℤ) ≫ g.hom))
  letI : Mono j := inclusion_mono D p
  letI : IsIso a := LogWeightZeroSheaf.isIso D p
  have h : imageSubobject i = imageSubobject j := Classical.choose_spec (exists_logWeightSubcomplex D 0) p
  rw [imageSubobject_mono, imageSubobject_mono] at h
  let t := Subobject.isoOfMkEqMk j i h.symm
  have ht : t.hom ≫ i = j := Subobject.ofMkLEMk_comp h.symm.le
  refine ⟨ordinaryTermIso (X := X) p ≪≫ asIso a ≪≫ t, ?_⟩
  apply (cancel_mono g.hom).1
  rw [Category.assoc, ordinary_component D p]
  simp only [Iso.trans_hom, asIso_hom, Category.assoc]
  exact congrArg (fun f => (ordinaryTermIso (X := X) p).hom ≫ a ≫ f) ht

#print axioms exists_iso

end CodexAIGC.LogWeightZeroDegree
