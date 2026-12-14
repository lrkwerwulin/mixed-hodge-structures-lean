import CodexAIGCLogWeightZeroOrdinaryInjective
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.CategoryTheory.Sites.LocallyBijective

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.LogWeightZeroSheaf

open CategoryTheory TopologicalSpace Opposite
  MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private def toWeight (V : Opens X.space) (p : ℕ) :
    HolomorphicForm X V p →ₗ[ℂ] logWeightSubmodule D V p 0 :=
  (ordinaryToLogSections D V p).codRestrict _ (LogWeightZeroSections.ordinary_mem D V p)

def presheafMap (p : ℕ) : holomorphicFormPresheaf X p ⟶ logWeightPresheaf D p 0 where
  app V := ModuleCat.ofHom (toWeight D V.unop p)
  naturality := by
    classical
    intro U V f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext e z
    change (if z ∈ chartDomain X ((V.unop : Set X.space) ∩ D.openComplement) e then
        (if z ∈ chartDomain X V.unop e then a.val e z else 0) else 0) =
      (if z ∈ chartDomain X ((V.unop : Set X.space) ∩ D.openComplement) e then
        (if z ∈ chartDomain X ((U.unop : Set X.space) ∩ D.openComplement) e then
          a.val e z else 0) else 0)
    by_cases hz : z ∈ chartDomain X ((V.unop : Set X.space) ∩ D.openComplement) e
    · have hU : z ∈ chartDomain X ((U.unop : Set X.space) ∩ D.openComplement) e :=
        ⟨hz.1, interior_mono (Set.inter_subset_inter_left _ (leOfHom f.unop)) hz.2⟩
      have hV : z ∈ chartDomain X V.unop e :=
        ⟨hz.1, interior_mono Set.inter_subset_left hz.2⟩
      simp only [if_pos hz, if_pos hU, if_pos hV]
    · simp only [if_neg hz]

def sheafMap (p : ℕ) : holomorphicFormSheaf X p ⟶ logWeightSheaf D p 0 :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).map
    (presheafMap D p)

/-- In every degree the original weight-zero sheaf of logarithmic forms
is identified with the ordinary holomorphic form sheaf by restriction. -/
theorem isIso (p : ℕ) : IsIso (sheafMap D p) := by
  let J := Opens.grothendieckTopology X.space
  let I := presheafMap D p
  have hI : Presheaf.IsLocallyInjective J I :=
    Presheaf.isLocallyInjective_of_injective J I (fun V a b h =>
      LogWeightZeroOrdinaryInjective.injective D V.unop p (congrArg Subtype.val h))
  have hS : Presheaf.IsLocallySurjective J I := (TopCat.Presheaf.isLocallySurjective_iff I).2 (by
    intro V a x hx
    obtain ⟨U, hUV, hxU, b, hb⟩ := LogWeightZeroSections.locally_lift D V p a x hx
    exact ⟨U, hUV, ⟨b, Subtype.ext hb⟩, hxU⟩)
  exact (J.W_iff I).1 (J.W_of_isLocallyBijective I)

#print axioms isIso

end CodexAIGC.LogWeightZeroSheaf
