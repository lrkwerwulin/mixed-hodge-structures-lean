import CodexAIGCNativeFiniteFreeSheafExtension
import CodexAIGCNativeGlobalSectionsScalarComparison

/-! Actual: the previously proved canonical global sections
mate is precisely the actual sheafification unit on whole-space sections.
Finite freeness derives its invertibility, rather than assuming it. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

lemma wholeSectionsScalarComparison_eq_toSheafify
    (A : NativeModuleSheaves.ModuleSheaf R X) :
    wholeSectionsScalarComparison X f A =
      (toSheafify (Opens.grothendieckTopology X)
        (A.obj ⋙ ModuleCat.extendScalars f)).app (op (⊤ : Opens X)) := by
  apply ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).injective
  simp only [wholeSectionsScalarComparison, Equiv.apply_symm_apply,
    Adjunction.homEquiv_unit]
  change (unit X f A).hom.app (op (⊤ : Opens X)) = _
  simp only [unit, adjunction, Sheaf.adjunction_unit_app_hom, NatTrans.comp_app]
  rfl

variable {ι : Type} [Fintype ι]
  (b : Module.Basis ι R (NativeFiniteFreeCoefficients.scalarModule f))
include b

lemma wholeSectionsScalarComparison_isIso
    (A : NativeModuleSheaves.ModuleSheaf R X) :
    IsIso (wholeSectionsScalarComparison X f A) := by
  letI := NativeFiniteFreeCoefficients.nativeExtension_toSheafify_isIso X f b A
  rw [wholeSectionsScalarComparison_eq_toSheafify]
  infer_instance

lemma wholeSectionsScalarComparisonNat_isIso :
    IsIso (wholeSectionsScalarComparisonNat X f) := by
  letI (A : NativeModuleSheaves.ModuleSheaf R X) :
      IsIso ((wholeSectionsScalarComparisonNat X f).app A) :=
    wholeSectionsScalarComparison_isIso X f b A
  exact NatIso.isIso_of_isIso_app _

lemma globalSectionsScalarComparisonNat_isIso :
    IsIso (globalSectionsScalarComparisonNat X f) := by
  letI := wholeSectionsScalarComparisonNat_isIso X f b
  unfold globalSectionsScalarComparisonNat
  infer_instance

end CodexAIGC.MixedHodge.NativeSheafCoefficients

