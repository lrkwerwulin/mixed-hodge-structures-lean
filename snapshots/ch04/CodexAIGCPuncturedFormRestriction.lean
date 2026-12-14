import CodexAIGCOpenRestrictedIso
import CodexAIGCHolomorphicFormGluing
import CodexAIGCCh04Sec01StatementsBase

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.PuncturedFormRestriction
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private def meet : Opens X.space ⥤ Opens X.space where
  obj V := V ⊓ D.openComplement
  map h := homOfLE (inf_le_inf_right _ (leOfHom h))

private theorem isSheaf (p : ℕ) : (puncturedFormPresheaf D p).IsSheaf := by
  let O := D.openComplement
  let f := O.inclusion'
  let G := (Opens.map f) ⋙ O.isOpenEmbedding.functor
  let A := holomorphicFormPresheaf X p
  let B : TopCat.Sheaf (ModuleCat ℂ) X.space :=
    ⟨A, HolomorphicFormGluing.isSheaf X p⟩
  let C := (TopCat.Sheaf.pushforward (ModuleCat ℂ) f).obj
    ((O.isOpenEmbedding.sheafPullback (ModuleCat ℂ)).obj B)
  have h (V : Opens X.space) : G.obj V = (meet D).obj V := by
    ext x
    change (∃ y : O, y.val ∈ V ∧ y.val = x) ↔ x ∈ V ∧ x ∈ O
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.property⟩
    · rintro ⟨hV, hO⟩
      exact ⟨⟨x, hO⟩, hV, rfl⟩
  let e : G ≅ meet D := NatIso.ofComponents (fun V => eqToIso (h V))
    (fun _ => Subsingleton.elim _ _)
  have hC : TopCat.Presheaf.IsSheaf (G.op ⋙ A) := C.property
  change TopCat.Presheaf.IsSheaf ((meet D).op ⋙ A)
  exact TopCat.Presheaf.isSheaf_of_iso (Functor.isoWhiskerRight (NatIso.op e).symm A) hC

set_option maxHeartbeats 350000 in
def presheafMap (p : ℕ) : holomorphicFormPresheaf X p ⟶ puncturedFormPresheaf D p where
  app V := ModuleCat.ofHom (formRestrict X
    (Set.inter_subset_left : ((V.unop : Set X.space) ∩ D.openComplement) ⊆ V.unop) p)
  naturality U V u := by
    classical
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext e z
    change (if z ∈ chartDomain X ((V.unop : Set X.space) ∩ D.openComplement) e then
        (if z ∈ chartDomain X V.unop e then a.val e z else 0) else 0) =
      (if z ∈ chartDomain X ((V.unop : Set X.space) ∩ D.openComplement) e then
        (if z ∈ chartDomain X ((U.unop : Set X.space) ∩ D.openComplement) e
          then a.val e z else 0) else 0)
    by_cases hz : z ∈ chartDomain X ((V.unop : Set X.space) ∩ D.openComplement) e
    · have hV : z ∈ chartDomain X V.unop e :=
        ⟨hz.1, interior_mono Set.inter_subset_left hz.2⟩
      have hU : z ∈ chartDomain X ((U.unop : Set X.space) ∩ D.openComplement) e :=
        ⟨hz.1, interior_mono (Set.inter_subset_inter_left _ (leOfHom u.unop)) hz.2⟩
      simp only [if_pos hz, if_pos hV, if_pos hU]
    · simp only [if_neg hz]

def sheafMap (p : ℕ) : holomorphicFormSheaf X p ⟶ puncturedFormSheaf D p :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).map (presheafMap D p)

theorem on_open (p : ℕ) (V : Opens X.space) (hV : V ≤ D.openComplement) :
    IsIso ((sheafMap D p).hom.app (op V)) := by
  let G := Opens.grothendieckTopology X.space
  let A := holomorphicFormPresheaf X p
  let B := puncturedFormPresheaf D p
  let u := presheafMap D p
  let a : A ⟶ (holomorphicFormSheaf X p).obj := CategoryTheory.toSheafify G A
  let b : B ⟶ (puncturedFormSheaf D p).obj := CategoryTheory.toSheafify G B
  letI : IsIso a := CategoryTheory.isIso_toSheafify G (HolomorphicFormGluing.isSheaf X p)
  letI : IsIso b := CategoryTheory.isIso_toSheafify G (isSheaf D p)
  letI : IsIso (u.app (op V)) := by
    let i := homOfLE (inf_le_left : V ⊓ D.openComplement ≤ V)
    haveI : IsIso i := homOfLE_isIso_of_eq _ (inf_eq_left.mpr hV)
    change IsIso (A.map i.op)
    infer_instance
  have h := NatTrans.congr_app (CategoryTheory.toSheafify_naturality G u) (op V)
  change u.app (op V) ≫ b.app (op V) =
    a.app (op V) ≫ (sheafMap D p).hom.app (op V) at h
  letI : IsIso (a.app (op V) ≫ (sheafMap D p).hom.app (op V)) := by
    rw [← h]
    infer_instance
  exact IsIso.of_isIso_comp_left (a.app (op V)) _

theorem restricted_isIso (p : ℕ) :
    IsIso ((TopCat.Sheaf.pullback (ModuleCat ℂ) D.inclusion).map (sheafMap D p)) :=
  OpenRestrictedIso.pullback_isIso ℂ D.openComplement (sheafMap D p) (on_open D p)

end CodexAIGC.PuncturedFormRestriction

#print axioms CodexAIGC.PuncturedFormRestriction.restricted_isIso
