import CodexAIGCRingCochainAugmentedCoefficient
import CodexAIGCRingContinuousSheafSections

/-! Restriction of coefficients preserves the actual flasque restriction
maps. The resulting acyclicity of the actual cochain terms is proved, not
requested as a comparison hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace

namespace CodexAIGC.RingCochainCoefficient
open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.RingContinuousSingular
variable {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S)
variable (T : TopCat.{0})

theorem restrict_isFlasque (A : ModuleSheaf S T) [TopCat.Sheaf.IsFlasque A] :
    TopCat.Sheaf.IsFlasque ((restrict T σ).obj A) := by
  constructor
  intro U V i
  change Epi ((ModuleCat.restrictScalars σ).map (A.obj.map i))
  infer_instance

local instance : (restrict T σ).PreservesZeroMorphisms := by
  letI := restrict_additive T σ
  infer_instance

variable [MetrizableSpace T]

theorem restrictedContinuousSheafTerm_acyclic (n : ℕ) :
    NativeGlobalSectionsAcyclic R T
      ((restrict T σ).obj ((MixedHodge.ContinuousSingular.continuousCochainSheafComplex S T).X n)) := by
  let A := (MixedHodge.ContinuousSingular.continuousCochainSheafComplex S T).X n
  letI : TopCat.Sheaf.IsFlasque A := metrizableContinuousSingularSheaf_isFlasque S n
  letI : TopCat.Sheaf.IsFlasque ((restrict T σ).obj A) := restrict_isFlasque σ T A
  exact MixedHodge.RingFlasque.ringFlasqueSheaf_globalSectionsAcyclic R ((restrict T σ).obj A)

theorem restrictedContinuousPlusTerm_acyclic (i : ℤ) :
    NativeGlobalSectionsAcyclic R T ((restrictPlus T σ (cochainPlus T S)).obj.X i) := by
  let C := MixedHodge.ContinuousSingular.continuousCochainSheafComplex S T
  let e := ComplexShape.embeddingUpNat
  by_cases hi : 0 ≤ i
  · have he : e.f (Int.toNat i) = i := by
      change (Int.toNat i : ℤ) = i
      exact Int.toNat_of_nonneg hi
    apply nativeGlobalSectionsAcyclic_of_iso R T
      ((restrict T σ).mapIso (C.extendXIso e he)).symm
    exact restrictedContinuousSheafTerm_acyclic σ T (Int.toNat i)
  · apply nativeGlobalSectionsAcyclic_of_isZero
    exact (restrict T σ).map_isZero (C.isZero_extend_X e i (by
      intro n hn
      change (n : ℤ) = i at hn
      omega))

end CodexAIGC.RingCochainCoefficient

#print axioms CodexAIGC.RingCochainCoefficient.restrict_isFlasque
#print axioms CodexAIGC.RingCochainCoefficient.restrictedContinuousSheafTerm_acyclic
#print axioms CodexAIGC.RingCochainCoefficient.restrictedContinuousPlusTerm_acyclic
