import CodexAIGCNativeCanonicalGodementGradedFunctor
import CodexAIGCModuleSubcomplexRangeRestrictionTransport
import CodexAIGCNativeRestrictionGodementSectionsWeight
import CodexAIGCNativeSheafFilteredMorphismData

/-! Prepared, unverified: actual coefficient restriction of the canonical
weighted Godement frontend. The endpoint maps are the already proved
restriction/Godement sections isomorphism, and weight preservation follows
from its actual selected-subobject naturality. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory NativeModuleSheaves NativeSheafCoefficients
  ModuleSubcomplexFiltrations ExactFunctorFiltrations
variable {K S : Type} [Field K] [Field S] {X : TopCat} (f : K →+* S)

local instance : (restrictComplex X f).PreservesMonomorphisms := by
  dsimp only [restrictComplex]
  infer_instance

local instance (T : Type) [Field T] :
    (NativeGodement.totalResolutionFunctor T X).PreservesMonomorphisms :=
  Functor.preservesMonomorphisms_of_map_exact _
    (((NativeGodement.totalResolutionFunctor T X).exact_tfae.out 2 1).mp
      (inferInstance : (NativeGodement.totalResolutionFunctor T X).PreservesHomology))

local instance (T : Type) [Field T] :
    ((nativeGlobalSections T X).mapHomologicalComplex (.up ℤ)).PreservesMonomorphisms := by
  letI : (nativeGlobalSections T X).PreservesMonomorphisms := inferInstance
  infer_instance

lemma BoundedFiltered.canonicalRestrictionWeightStep (C : BoundedFiltered S X) (i a : ℤ) :
    ∀ x, x ∈ ((BoundedWeightedCochain.restrict f C.canonicalGodementWeighted).weighted.weight i).step a ↔
      x ∈ termRange (restrictedGodementSectionsWeightStep X f C a) i := by
  intro x
  change x ∈ termRange (mappedSubobject (nativeGodementSectionsComplexFunctor S X)
    (C.weight.step a)) i ↔ _
  rw [restrictedGodementSectionsWeightStep_nested]
  rw [mappedTermRange_restrict]
  let y : ((nativeGodementSectionsComplexFunctor S X).obj C.complex).X i := x
  exact Iff.of_eq (congrArg (fun P => y ∈ termRange P i)
    (mappedSubobject_comp (NativeGodement.totalResolutionFunctor S X)
      ((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)) (C.weight.step a)).symm)

lemma BoundedFiltered.canonicalRestrictedSourceWeightStep (C : BoundedFiltered S X)
    (i a : ℤ) :
    ((C.restrictCoefficients f).canonicalGodementWeighted.weighted.weight i).step a =
      termRange (godementRestrictedSectionsWeightStep X f C a) i := by
  change termRange (mappedSubobject (nativeGodementSectionsComplexFunctor K X)
    (mappedSubobject (restrictComplex X f) (C.weight.step a))) i = _
  rw [godementRestrictedSectionsWeightStep_nested]
  exact congrArg (fun P => termRange P i)
    (mappedSubobject_comp (NativeGodement.totalResolutionFunctor K X)
      ((nativeGlobalSections K X).mapHomologicalComplex (.up ℤ))
      (mappedSubobject (restrictComplex X f) (C.weight.step a))).symm

def BoundedFiltered.canonicalGodementRestrictionIso (C : BoundedFiltered S X) :
    BoundedWeightedCochain.restrict f C.canonicalGodementWeighted ≅
      (C.restrictCoefficients f).canonicalGodementWeighted where
  hom := {
    chainMap := ((restrictGodementSectionsNatIso X f).app C.complex).hom
    weight_preserves i a := by
      rw [C.canonicalRestrictedSourceWeightStep f i a]
      rintro x ⟨y, hy, rfl⟩
      exact mappedTermRange_naturalIso_map_le (restrictGodementSectionsNatIso X f)
        (C.weight.step a) i ⟨y, (C.canonicalRestrictionWeightStep f i a y).mp hy, rfl⟩ }
  inv := {
    chainMap := ((restrictGodementSectionsNatIso X f).app C.complex).inv
    weight_preserves i a := by
      rintro x ⟨y, hy, rfl⟩
      apply (C.canonicalRestrictionWeightStep f i a _).mpr
      rw [C.canonicalRestrictedSourceWeightStep f i a] at hy
      exact mappedTermRange_naturalIso_map_le (restrictGodementSectionsNatIso X f).symm
        (C.weight.step a) i ⟨y, hy, rfl⟩ }
  hom_inv_id := by
    apply WeightedCochainComplex.Map.ext
    exact ((restrictGodementSectionsNatIso X f).app C.complex).hom_inv_id
  inv_hom_id := by
    apply WeightedCochainComplex.Map.ext
    exact ((restrictGodementSectionsNatIso X f).app C.complex).inv_hom_id

def canonicalGodementRestrictionNatIso :
    canonicalGodementWeightedFunctor (K := S) (X := X) ⋙
      BoundedWeightedCochain.restrictFunctor f ≅
    restrictWeightedFunctor f ⋙ canonicalGodementWeightedFunctor :=
  NatIso.ofComponents (fun C => C.canonicalGodementRestrictionIso f) (fun g => by
    apply WeightedCochainComplex.Map.ext
    exact (restrictGodementSectionsNatIso X f).hom.naturality g.chainMap)

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
