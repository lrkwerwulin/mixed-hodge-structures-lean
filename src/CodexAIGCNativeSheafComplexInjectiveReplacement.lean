import CodexAIGCNativeModuleDerivedGlobalSections
import Mathlib.Algebra.Homology.ModelCategory.Injective

/-! Actual bounded-below native sheaf complexes admit genuine injective
quasi-isomorphic replacements, derived by native CM5a rather than assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits ZeroObject
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeSheafComplex_injective_replacement
    (K : CochainComplex (ModuleSheaf R X) ℤ) (d : ℤ) [K.IsStrictlyGE d] :
    ∃ I : CochainComplex (ModuleSheaf R X) ℤ,
      I.IsStrictlyGE (d-1) ∧ ∃ i : K ⟶ I,
      Mono i ∧ QuasiIso i ∧ (∀ n : ℤ, Injective (I.X n)) ∧ I.IsKInjective := by
  haveI : K.IsStrictlyGE ((d-1)+1) := by
    simpa only [sub_add_cancel] using (inferInstance : K.IsStrictlyGE d)
  obtain ⟨I, hI, i, p, hm, hq, hp, _⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.cm5a
      (f := (0 : K ⟶ (0 : CochainComplex (ModuleSheaf R X) ℤ))) (d-1)
  have hi : ∀ n : ℤ, Injective (I.X n) :=
    (CochainComplex.degreewiseEpiWithInjectiveKernel_iff_of_isZero p
      (isZero_zero _)).mp hp
  letI := hI
  letI (n : ℤ) : Injective (I.X n) := hi n
  exact ⟨I, hI, i, hm, hq, hi, CochainComplex.isKInjective_of_injective I (d-1)⟩

def nativeComplexInjectiveReplacement
    (K : CochainComplex (ModuleSheaf R X) ℤ) (d : ℤ) [K.IsStrictlyGE d] :
    CochainComplex (ModuleSheaf R X) ℤ :=
  Classical.choose (nativeSheafComplex_injective_replacement R X K d)

lemma nativeComplexInjectiveReplacement_spec
    (K : CochainComplex (ModuleSheaf R X) ℤ) (d : ℤ) [K.IsStrictlyGE d] :
    (nativeComplexInjectiveReplacement R X K d).IsStrictlyGE (d-1) ∧
      ∃ i : K ⟶ nativeComplexInjectiveReplacement R X K d,
      Mono i ∧ QuasiIso i ∧
        (∀ n : ℤ, Injective ((nativeComplexInjectiveReplacement R X K d).X n)) ∧
        (nativeComplexInjectiveReplacement R X K d).IsKInjective :=
  Classical.choose_spec (nativeSheafComplex_injective_replacement R X K d)

instance nativeComplexInjectiveReplacement_isStrictlyGE
    (K : CochainComplex (ModuleSheaf R X) ℤ) (d : ℤ) [K.IsStrictlyGE d] :
    (nativeComplexInjectiveReplacement R X K d).IsStrictlyGE (d-1) :=
  (nativeComplexInjectiveReplacement_spec R X K d).1

def nativeComplexInjectiveReplacementι
    (K : CochainComplex (ModuleSheaf R X) ℤ) (d : ℤ) [K.IsStrictlyGE d] :
    K ⟶ nativeComplexInjectiveReplacement R X K d :=
  Classical.choose (nativeComplexInjectiveReplacement_spec R X K d).2

lemma nativeComplexInjectiveReplacementι_spec
    (K : CochainComplex (ModuleSheaf R X) ℤ) (d : ℤ) [K.IsStrictlyGE d] :
    Mono (nativeComplexInjectiveReplacementι R X K d) ∧
      QuasiIso (nativeComplexInjectiveReplacementι R X K d) ∧
      (∀ n : ℤ, Injective ((nativeComplexInjectiveReplacement R X K d).X n)) ∧
      (nativeComplexInjectiveReplacement R X K d).IsKInjective :=
  Classical.choose_spec (nativeComplexInjectiveReplacement_spec R X K d).2

instance nativeComplexInjectiveReplacementι_mono
    (K : CochainComplex (ModuleSheaf R X) ℤ) (d : ℤ) [K.IsStrictlyGE d] :
    Mono (nativeComplexInjectiveReplacementι R X K d) :=
  (nativeComplexInjectiveReplacementι_spec R X K d).1

instance nativeComplexInjectiveReplacementι_quasiIso
    (K : CochainComplex (ModuleSheaf R X) ℤ) (d : ℤ) [K.IsStrictlyGE d] :
    QuasiIso (nativeComplexInjectiveReplacementι R X K d) :=
  (nativeComplexInjectiveReplacementι_spec R X K d).2.1

instance nativeComplexInjectiveReplacement_degree_injective
    (K : CochainComplex (ModuleSheaf R X) ℤ) (d : ℤ) [K.IsStrictlyGE d] (n : ℤ) :
    Injective ((nativeComplexInjectiveReplacement R X K d).X n) :=
  (nativeComplexInjectiveReplacementι_spec R X K d).2.2.1 n

instance nativeComplexInjectiveReplacement_isKInjective
    (K : CochainComplex (ModuleSheaf R X) ℤ) (d : ℤ) [K.IsStrictlyGE d] :
    (nativeComplexInjectiveReplacement R X K d).IsKInjective :=
  (nativeComplexInjectiveReplacementι_spec R X K d).2.2.2

def nativeComplexGlobalSectionsRepresentative
    (K : CochainComplex (ModuleSheaf R X) ℤ) (d : ℤ) [K.IsStrictlyGE d] :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  ((nativeGlobalSections R X).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (nativeComplexInjectiveReplacement R X K d)

end CodexAIGC.MixedHodge.NativeModuleSheaves
