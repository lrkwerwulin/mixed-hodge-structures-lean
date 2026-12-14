import CodexAIGCWeightedTateReindex

/-! Prepared, unverified: weight reindexing maps full actual filtered-QI diagrams. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open CategoryTheory
namespace WeightedCochainComplex.Map
variable {K : Type} [Field K] {C D : WeightedCochainComplex K}

theorem weightReindex_graded_square (f : Map C D) (s a : ℤ) :
    (C.weightReindexGradedIso s a).hom ≫ f.weightGradedMap (a+s) =
      (f.weightReindex s).weightGradedMap a ≫ (D.weightReindexGradedIso s a).hom := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (((C.weightReindex s).weight i).gradedDenominator a).mkQ_surjective x
  change f.gradedLinear (a+s) i (C.weightReindexGradedEquiv s a i (gradedClass _ _ v)) =
    D.weightReindexGradedEquiv s a i ((f.weightReindex s).gradedLinear a i (gradedClass _ _ v))
  rw [weightReindexGradedEquiv_class]
  change gradedMap _ _ _ _ _ _ _ (gradedClass _ _ v) =
    D.weightReindexGradedEquiv s a i (gradedMap _ _ _ _ _ _ _ (gradedClass _ _ v))
  rw [gradedMap_class,gradedMap_class,weightReindexGradedEquiv_class]
  rfl
end WeightedCochainComplex.Map

namespace BoundedWeightedCochain
variable {K : Type} [Field K] {C D : BoundedWeightedCochain K}
theorem weightReindex_filteredQuasiIso (f : C ⟶ D) (hf : filteredQuasiIso f) (s : ℤ) :
    filteredQuasiIso ((weightReindexFunctor s).map f) := by
  intro a
  have h := f.weightReindex_graded_square s a
  have he : (f.weightReindex s).weightGradedMap a =
      (C.weighted.weightReindexGradedIso s a).hom ≫ f.weightGradedMap (a+s) ≫
        (D.weighted.weightReindexGradedIso s a).inv := by
    have hh := congrArg (fun t => t ≫ (D.weighted.weightReindexGradedIso s a).inv) h
    simpa only [Category.assoc,Iso.hom_inv_id,Category.comp_id] using hh.symm
  change QuasiIso ((f.weightReindex s).weightGradedMap a)
  rw [he]
  letI : QuasiIso (f.weightGradedMap (a+s)) := hf (a+s)
  infer_instance
end BoundedWeightedCochain
end CodexAIGC.MixedHodge