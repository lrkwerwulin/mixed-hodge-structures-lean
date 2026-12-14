import CodexAIGCCanonicalTruncationKernel
import CodexAIGCDerivedEvaluationHomology
import CodexAIGCSingleDegreeShiftIso
import CodexAIGCNativeObjectComplexDerivedGlobalSectionsIso

/-! The canonical truncation describes the kernel of the edge computed by
an actual K-injective resolution of a bounded-below sheaf complex. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.DerivedEvaluationHomology

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.NativeSheafCoefficients MixedHodge.PetersSteenbrink.Ch04

variable (R : Type) [CommRing R] (T : TopCat)

local instance : HasDerivedCategory (ModuleSheaf R T) :=
  HasDerivedCategory.standard (ModuleSheaf R T)

private abbrev one (A : ModuleSheaf R T) (n : ℤ) :=
  CanonicalGradedLowerBound.singleDegreePlus R T A n

private abbrev shiftedInjective (A : ModuleSheaf R T) (n : ℤ) :=
  (nativeInjectiveResolutionExtendedComplex R T A)⟦-n⟧

private def shiftAugmentation (A : ModuleSheaf R T) (n : ℤ) :
    (one R T A n).obj ⟶ shiftedInjective R T A n :=
  (SingleDegreeShiftIso.iso A n).hom ≫
    (((HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat A 0 0 rfl).inv ≫
      nativeInjectiveResolutionExtendedι R T A)⟦-n⟧')

private theorem shiftAugmentation_quasiIso (A : ModuleSheaf R T) (n : ℤ) :
    QuasiIso (shiftAugmentation R T A n) := by
  unfold shiftAugmentation
  infer_instance

theorem edge_kernel (C : CochainComplex.Plus (ModuleSheaf R T))
    (I : Complex R T) [I.IsKInjective] (u : C.obj ⟶ I) [QuasiIso u] (n : ℤ) :
    hypercohomologyImage C ((canonicalFiltered C).weight.step (n-1)) n =
      LinearMap.ker (edge R T C I u n).hom := by
  let F := V R T
  let H := hypercohomologyComparisonFunctor T R n
  let A := CanonicalGradedLowerBound.canonicalStepPlus R T C n
  let B := one R T (C.obj.homology n) n
  let f := CanonicalGradedLowerBound.canonicalStepToSingle R T C n
  let i := CanonicalTruncationHyperEpi.inclusion R T C n
  let J := nativePlusInjectiveComplex R T A
  let a := nativeComplexInjectiveReplacementι R T A.obj (nativePlusLowerBound R T A)
  let J' := shiftedInjective R T (C.obj.homology n) n
  let b := shiftAugmentation R T (C.obj.homology n) n
  letI : J'.IsKInjective := by unfold J' shiftedInjective; infer_instance
  letI : QuasiIso b := shiftAugmentation_quasiIso R T (C.obj.homology n) n
  letI : QuasiIso a := by unfold a; infer_instance
  letI : J.IsKInjective := by unfold J; infer_instance
  let J₀ := nativeInjectiveResolutionExtendedComplex R T (C.obj.homology n)
  letI : J₀.IsStrictlyGE 0 := by
    unfold J₀ nativeInjectiveResolutionExtendedComplex
    infer_instance
  have hGE : J'.IsStrictlyGE n := J₀.isStrictlyGE_shift 0 (-n) n (by omega)
  letI := hGE
  letI : IsIso (edge R T B J' b n) := isIso_of_previous_term_zero R T B J' b n
    (J'.isZero_of_isStrictlyGE n (n-1) (by omega))
  obtain ⟨j,⟨hj⟩⟩ := KInjectiveLift.exists_lift a (i.hom ≫ u)
  obtain ⟨g,⟨hg⟩⟩ := KInjectiveLift.exists_lift a (f.hom ≫ b)
  let e := singleObjHomologySelfIso (.up ℤ) n (C.obj.homology n)
  let α := asIso (edge R T B J' b n) ≪≫ F.mapIso e
  have hs : homologyMap f.hom n ≫ e.hom = homologyMap i.hom n :=
    CanonicalTruncationComparison.step_to_single_homology_normalized
      C.obj A.obj n i.hom (CanonicalGradedLowerBound.canonicalStepCycles R T C n)
      (Classical.choose_spec (CanonicalGradedLowerBound.exists_canonicalStepCycles R T C n)).1
      f.hom (Classical.choose_spec (CanonicalGradedLowerBound.exists_canonicalStepToSingle R T C n)).1
  apply CanonicalTruncationKernel.image_eq_kernel R T C n (edge R T C I u n) α
  have hi := edge_square R T i J I a u j hj.symm n
  have hf := edge_square R T f J J' a b g hg.symm n
  change H.map i ≫ edge R T C I u n =
    H.map f ≫ edge R T B J' b n ≫ F.map e.hom
  rw [hi, ← Category.assoc, hf, Category.assoc, ← F.map_comp, hs]

end CodexAIGC.DerivedEvaluationHomology

#print axioms CodexAIGC.DerivedEvaluationHomology.edge_kernel
