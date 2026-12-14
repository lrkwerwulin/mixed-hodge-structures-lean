import CodexAIGCZeroSheafConsequences
import CodexAIGCComparisonConstantHom
import CodexAIGCNativeGeneralSheafMixedHodgeMorphisms

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped TensorProduct
namespace CodexAIGC.ZeroSheafMHC
open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.NativeSheafFilteredComplexData
variable (R : Subring ℝ) [IsNoetherianRing R] [CanonicalRationalization.HasField R]
variable (T : TopCat)
local instance (A B : Type) [CommRing A] [CommRing B] (f : A →+* B) :
    (restrictComplex T f).PreservesZeroMorphisms := by
  dsimp only [restrictComplex]
  infer_instance

abbrev K := CanonicalRationalization.Carrier R

def native : BoundedBifiltered ℂ T := ZeroSheafFiltrations.bifiltered ℂ T

def rationalized : BoundedFiltered (K R) T :=
  (native T).weightFrontend.restrictCoefficients (algebraMap (K R) ℂ)

def source : CochainComplex.Plus (ModuleSheaf R T) :=
  restrictPlus T (algebraMap R (K R)) (rationalized R T).toPlus

theorem native_zero : IsZero (native T).complex := ZeroSheafFiltrations.isZero ℂ T

theorem rationalized_zero : IsZero (rationalized R T).complex :=
  ZeroSheafConsequences.restrict_zero _ (native_zero T)

theorem source_zero : IsZero (source R T).obj :=
  ZeroSheafConsequences.restrict_zero _ (rationalized_zero R T)

theorem source_identity_quasiIso :
    (CochainComplex.Plus.quasiIso (ModuleSheaf R T)) (𝟙 (source R T)) := by
  change QuasiIso (𝟙 _)
  infer_instance

theorem rationalized_identity_quasiIso :
    FilteredQuasiIso (K R) T (𝟙 (rationalized R T)) := by
  intro a
  change QuasiIso ((gradedFunctor (K R) T a).map (𝟙 _))
  rw [CategoryTheory.Functor.map_id]
  infer_instance

variable {R T} (H : NativeGeneralSheafMixedHodgeComplex R T)

def alpha : SourceLinearSheafComparison T (algebraMap R (K R))
    (source R T) (rationalized R T).toPlus :=
  H.firstComparison.map ((Functor.const _).obj (source R T))
    (ComparisonConstantHom.preserves _ (source_identity_quasiIso R T))

def beta : SourceLinearWeightedSheafComparison (algebraMap (K R) ℂ)
    (rationalized R T) (native T).weightFrontend :=
  H.secondComparison.map ((Functor.const _).obj (rationalized R T))
    (ComparisonConstantHom.preserves _ (rationalized_identity_quasiIso R T))

theorem alpha_pseudoIso : (alpha H).IsPseudoIso := source_identity_quasiIso R T

theorem beta_graded_pseudoIso (a : ℤ) : ((beta H).graded a).IsPseudoIso := by
  change QuasiIso ((gradedFunctor (K R) T a).map (𝟙 _))
  rw [CategoryTheory.Functor.map_id]
  infer_instance

theorem beta_graded_mate_iso (a n : ℤ) :
    IsIso (sourceLinearSheafHypercohomologyMate T (algebraMap (K R) ℂ)
      (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := K R))
      ((beta H).graded a) n) :=
  ZeroSheafConsequences.mate_iso _ _ _
    (ZeroSheafConsequences.graded_zero _ (rationalized_zero R T) a)
    (ZeroSheafConsequences.graded_zero _ (native_zero T) a) n

def target : NativeGeneralSheafMixedHodgeComplex R T where
  source := source R T
  cohomology_finite n := ZeroSheafConsequences.hyper_finite _ (source_zero R T) n
  rationalized := rationalized R T
  native := native T
  firstComparison := alpha H
  firstComparison_sheaf_iso :=
    ZeroSheafConsequences.augmented_iso _ _ _ (alpha_pseudoIso H) (rationalized_zero R T)
  secondComparison := beta H
  secondComparison_graded_sheaf_iso a :=
    ZeroSheafConsequences.augmented_iso _ _ _ (beta_graded_pseudoIso H a)
      (ZeroSheafConsequences.graded_zero _ (native_zero T) a)
  graded_comparison_induced_structure := beta_graded_mate_iso H
  graded_cohomology_finite a n := ZeroSheafConsequences.hyper_finite _
    (ZeroSheafConsequences.graded_zero _ (rationalized_zero R T) a) n
  graded_differential_strict a :=
    ZeroSheafConsequences.differential_strict _
      (ZeroSheafConsequences.godement_zero _
        (ZeroSheafConsequences.graded_zero _ (native_zero T) a))
  graded_cohomology_pure a n := by
    letI := ModuleCat.subsingleton_of_isZero
      (ZeroSheafConsequences.hyper_zero (weightedGradedPlus (rationalized R T) a)
        (ZeroSheafConsequences.graded_zero _ (rationalized_zero R T) a) n)
    exact ZeroSheafConsequences.pure_of_subsingleton _ _

def toTarget : H ⟶ target H where
  source := 0
  rationalized := ZeroSheafFiltrations.zeroMap (K R) T _ _
  native := ZeroSheafFiltrations.zeroBifilteredMap T _ _
  firstComparison := ComparisonConstantHom.hom _ (source_identity_quasiIso R T) H.firstComparison
  first_source := rfl
  first_target := by
    apply ObjectProperty.hom_ext
    change 0 = (restrictComplex T (algebraMap R (K R))).map 0
    exact (Functor.map_zero _ _ _).symm
  secondComparison := ComparisonConstantHom.hom _
    (rationalized_identity_quasiIso R T) H.secondComparison
  second_source := rfl
  second_target := by
    apply WeightedMap.ext
    change 0 = (restrictComplex T (algebraMap (K R) ℂ)).map 0
    exact (Functor.map_zero _ _ _).symm

theorem exists_target :
    ∃ Z : NativeGeneralSheafMixedHodgeComplex R T,
      IsZero Z.source.obj ∧ IsZero Z.rationalized.complex ∧ IsZero Z.native.complex ∧
      ∃ u : H ⟶ Z, u.source.hom = 0 ∧ u.rationalized.chainMap = 0 ∧
        u.native.weighted.chainMap = 0 :=
  ⟨target H, source_zero R T, rationalized_zero R T, native_zero T,
    toTarget H, rfl, rfl, rfl⟩

end CodexAIGC.ZeroSheafMHC
