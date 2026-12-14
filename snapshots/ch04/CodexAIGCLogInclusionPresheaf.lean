import CodexAIGCCh04Sec01StatementsCore
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.CategoryTheory.Abelian.FunctorCategory

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.LogInclusionPresheaf

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite TopologicalSpace
  MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

abbrev P := (Opens X.space)ᵒᵖ ⥤ ModuleCat.{0} ℂ

local instance : HasZeroMorphisms (TopCat.Presheaf (ModuleCat ℂ) X.space) :=
  inferInstanceAs (HasZeroMorphisms (P (X := X)))

def logD (p : ℕ) : logFormPresheaf D p ⟶ logFormPresheaf D (p+1) where
  app V := ModuleCat.ofHom (logFormDerivative D V.unop p)
  naturality := by
    intro V W f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact LinearMap.congr_fun
      (formDerivative_restrict X (Set.inter_subset_inter_left _ (leOfHom f.unop)) p) a.val

def puncturedD (p : ℕ) : puncturedFormPresheaf D p ⟶ puncturedFormPresheaf D (p+1) where
  app V := ModuleCat.ofHom (formDerivative X ((V.unop : Set X.space) ∩ D.openComplement) p)
  naturality := by
    intro V W f
    apply ModuleCat.hom_ext
    exact formDerivative_restrict X (Set.inter_subset_inter_left _ (leOfHom f.unop)) p

private theorem logD_squared (p : ℕ) : logD D p ≫ logD D (p+1) = 0 := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  exact LinearMap.congr_fun
    (formDerivative_squared X ((V.unop : Set X.space) ∩ D.openComplement) p) a.val

private theorem puncturedD_squared (p : ℕ) : puncturedD D p ≫ puncturedD D (p+1) = 0 := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  exact formDerivative_squared X ((V.unop : Set X.space) ∩ D.openComplement) p

def logarithmic : CochainComplex (P (X := X)) ℕ :=
  CochainComplex.of (logFormPresheaf D) (logD D) (logD_squared D)

def punctured : CochainComplex (P (X := X)) ℕ :=
  CochainComplex.of (puncturedFormPresheaf D) (puncturedD D) (puncturedD_squared D)

def term (p : ℕ) : logFormPresheaf D p ⟶ puncturedFormPresheaf D p where
  app V := ModuleCat.ofHom (logarithmicFormSubmodule D V.unop p).subtype
  naturality := by
    intro V W f
    apply ModuleCat.hom_ext
    rfl

def mapNat : logarithmic D ⟶ punctured D :=
  CochainComplex.ofHom (term D) (by
    intro p
    have hlog : (logarithmic D).d p (p+1) = logD D p :=
      CochainComplex.of_d (logFormPresheaf D) (logD D) p
    have hpun : (punctured D).d p (p+1) = puncturedD D p :=
      CochainComplex.of_d (puncturedFormPresheaf D) (puncturedD D) p
    rw [hlog,hpun]
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl)

instance term_mono (p : ℕ) : Mono (term D p) := by
  letI : ∀ V : (Opens X.space)ᵒᵖ, Mono ((term D p).app V) := fun V =>
    (ModuleCat.mono_iff_injective _).2 (fun _ _ h => Subtype.ext h)
  exact NatTrans.mono_of_mono_app (term D p)

private abbrev E := ComplexShape.embeddingUpNat

def mapInt : (logarithmic D).extend E ⟶ (punctured D).extend E :=
  extendMap (mapNat D) E

instance mapInt_mono : Mono (mapInt D) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  by_cases hn : 0 ≤ n
  · obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le hn
    unfold mapInt
    have hf := extendMap_f (mapNat D) E (rfl : E.f p = (p : ℤ))
    erw [hf]
    haveI : Mono ((mapNat D).f p) := term_mono D p
    infer_instance
  · have hzero := (logarithmic D).isZero_extend_X E n (fun p hp => by
      change (p : ℤ) = n at hp
      omega)
    exact ⟨fun f g _ => hzero.eq_of_tgt f g⟩

#print axioms mapNat
#print axioms mapInt_mono

end CodexAIGC.LogInclusionPresheaf
