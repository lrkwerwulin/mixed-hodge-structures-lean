import CodexAIGCNativeObjectDerivedMaps
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! Prepared, unverified: an actual short exact sequence of sheaves gives
an actual short exact sequence of the degree-zero complexes used by the
native object/complex RΓ dictionary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory HomologicalComplex CategoryTheory.Limits
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def nativeSheafObjectComplexFunctor :
    ModuleSheaf R X ⥤ CochainComplex (ModuleSheaf R X) ℤ :=
  CochainComplex.single₀ (ModuleSheaf R X) ⋙
    ComplexShape.embeddingUpNat.extendFunctor (ModuleSheaf R X)

instance nativeSheafObjectComplexFunctor_additive :
    (nativeSheafObjectComplexFunctor R X).Additive := by
  unfold nativeSheafObjectComplexFunctor
  infer_instance

def nativeSheafObjectComplexSingleIso :
    nativeSheafObjectComplexFunctor R X ≅
      HomologicalComplex.single (ModuleSheaf R X) (.up ℤ) 0 :=
  NatIso.ofComponents (fun S => extendSingleIso ComplexShape.embeddingUpNat S 0 0 rfl) (by
    intro S T f
    apply HomologicalComplex.hom_ext
    intro j
    by_cases hj : j = 0
    · subst hj
      change (extendMap ((CochainComplex.single₀ (ModuleSheaf R X)).map f)
        ComplexShape.embeddingUpNat).f 0 ≫ _ = _
      rw [extendMap_f ((CochainComplex.single₀ (ModuleSheaf R X)).map f)
        ComplexShape.embeddingUpNat (show ComplexShape.embeddingUpNat.f (0 : ℕ) = (0 : ℤ) from rfl)]
      simp only [extendSingleIso_hom_f, single_map_f_self]
      simp [Category.assoc, extendSingleIso_hom_f, single_map_f_self]
    · exact (isZero_single_obj_X (.up ℤ) 0 T j hj).eq_of_tgt _ _)

def nativeSheafObjectShortComplex (S : ShortComplex (ModuleSheaf R X)) :
    ShortComplex (CochainComplex (ModuleSheaf R X) ℤ) :=
  S.map (nativeSheafObjectComplexFunctor R X)

lemma nativeSheafObjectShortComplex_shortExact
    (S : ShortComplex (ModuleSheaf R X)) (hS : S.ShortExact) :
    (nativeSheafObjectShortComplex R X S).ShortExact := by
  letI : Mono S.f := hS.mono_f
  letI : Epi S.g := hS.epi_g
  exact ShortComplex.shortExact_of_iso
    (ShortComplex.mapNatIso S (nativeSheafObjectComplexSingleIso R X)).symm
    (hS.map (HomologicalComplex.single (ModuleSheaf R X) (.up ℤ) 0))

end CodexAIGC.MixedHodge.NativeModuleSheaves
