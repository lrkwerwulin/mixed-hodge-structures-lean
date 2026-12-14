import CodexAIGCGenericWeightedCohomologyRestriction
import CodexAIGCGenericCohomologyWeightRestriction

/-! Prepared: restriction of scalars on actual weight-graded homology,
identified with the canonical stable-page dictionary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
variable {K S : Type} [Field K] [Field S] (f : K →+* S)
  (D : BoundedWeightedCochain S)

def restrictedCohomologyNumeratorMap (a n : ℤ) :
    ((restrict f D).weighted.cohomologyWeight n).step a →ₗ[K]
      (ModuleCat.restrictScalars f).obj (ModuleCat.of S ((D.weighted.cohomologyWeight n).step a)) where
  toFun x := ⟨(mappedCohomologyIso (ModuleCat.restrictScalars f) D.weighted.complex n).hom x.val,
    (restrictedCohomology_weight_iff f D n a x.val).mpr x.property⟩
  map_add' x y := Subtype.ext
    ((mappedCohomologyIso (ModuleCat.restrictScalars f) D.weighted.complex n).hom.hom.map_add x.val y.val)
  map_smul' k x := Subtype.ext
    ((mappedCohomologyIso (ModuleCat.restrictScalars f) D.weighted.complex n).hom.hom.map_smul k x.val)

def restrictedCohomologyGradedMap (a n : ℤ) :
    ((restrict f D).weighted.cohomologyWeight n).Graded a →ₗ[K]
      (ModuleCat.restrictScalars f).obj (ModuleCat.of S ((D.weighted.cohomologyWeight n).Graded a)) :=
  (relativeSubspace (((restrict f D).weighted.cohomologyWeight n).step a)
    (((restrict f D).weighted.cohomologyWeight n).step (a-1))).liftQ
    (((ModuleCat.restrictScalars f).map (ModuleCat.ofHom
      (gradedClass ((D.weighted.cohomologyWeight n).step a)
        ((D.weighted.cohomologyWeight n).step (a-1))))).hom.comp
      (restrictedCohomologyNumeratorMap f D a n)) (by
        intro x hx
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        exact (restrictedCohomology_weight_iff f D n (a-1) x.val).mpr hx)

theorem restrictedCohomologyGradedMap_stable_square (a n : ℤ) :
    ((restrict f D).weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom ≫
      ModuleCat.ofHom (restrictedCohomologyGradedMap f D a n) =
    restrictedStablePageHom f D a n ≫ (ModuleCat.restrictScalars f).map
      (D.weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace ((restrict f D).weighted.stableCycles a n)
    ((restrict f D).weighted.stableBoundaries a n)).mkQ_surjective x
  change gradedClass ((D.weighted.cohomologyWeight n).step a)
      ((D.weighted.cohomologyWeight n).step (a-1))
      ⟨(mappedCohomologyIso (ModuleCat.restrictScalars f) D.weighted.complex n).hom
        ((restrict f D).weighted.cohomologyProjection n ⟨v.val,v.property.2⟩),_⟩ =
    gradedClass ((D.weighted.cohomologyWeight n).step a)
      ((D.weighted.cohomologyWeight n).step (a-1))
      ⟨D.weighted.cohomologyProjection n ⟨v.val,v.property.2⟩,_⟩
  congr 1
  apply Subtype.ext
  exact restrictedCohomology_projection f D n ⟨v.val,v.property.2⟩

theorem restrictedCohomologyWeightGradedHom_eq (a n : ℤ) :
    restrictedCohomologyWeightGradedHom f D a n =
      ModuleCat.ofHom (restrictedCohomologyGradedMap f D a n) := by
  apply (cancel_epi ((restrict f D).weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom).mp
  change ((restrict f D).weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom ≫
    (((restrict f D).weighted.stablePageGradedHomologyEquiv a n).toModuleIso.inv ≫ _) = _
  rw [Iso.hom_inv_id_assoc]
  exact (restrictedCohomologyGradedMap_stable_square f D a n).symm

end CodexAIGC.MixedHodge.BoundedWeightedCochain