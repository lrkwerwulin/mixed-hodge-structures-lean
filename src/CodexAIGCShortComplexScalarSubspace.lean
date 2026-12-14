import CodexAIGCShortComplexScalarFiltration

/-! Prepared and unverified: arbitrary ambient scalar subspaces commute
with the actual flat cycle restriction and cohomology projection. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.ShortComplexScalarCycles
open CategoryTheory Comparison
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  (hf : (algebraMap R S).Flat) (T : ShortComplex (ModuleCat R))

theorem tensorCyclesEquiv_subspace (P : Submodule S (S ⊗[R] T.X₂)) :
    letI := extendScalars_preservesHomology (algebraMap R S) hf
    (P.comap (T.moduleCatLeftHomologyData.i.hom.baseChange S)).map
      (tensorCyclesEquiv hf T).toLinearMap =
    (P.comap (NativeScalarExtension.tensorEquiv (S:=S) T.X₂).toLinearMap).comap
      (T.map (ModuleCat.extendScalars (algebraMap R S))).moduleCatLeftHomologyData.i.hom := by
  letI := extendScalars_preservesHomology (algebraMap R S) hf
  let e := tensorCyclesEquiv hf T
  rw [Submodule.map_equiv_eq_comap_symm]
  ext y
  change (T.moduleCatLeftHomologyData.i.hom.baseChange S) (e.symm y) ∈ P ↔
    NativeScalarExtension.tensorEquiv (S:=S) T.X₂
      ((T.map (ModuleCat.extendScalars (algebraMap R S))).moduleCatLeftHomologyData.i.hom y) ∈ P
  have h := tensorCyclesEquiv_embedding hf T (e.symm y)
  change NativeScalarExtension.tensorEquiv (S:=S) T.X₂
    ((T.map (ModuleCat.extendScalars (algebraMap R S))).moduleCatLeftHomologyData.i.hom
      (e (e.symm y))) = (T.moduleCatLeftHomologyData.i.hom.baseChange S) (e.symm y) at h
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h]

theorem tensorQuotientHomologyEquiv_subspace (P : Submodule S (S ⊗[R] T.X₂)) :
    letI := extendScalars_preservesHomology (algebraMap R S) hf
    ((P.comap (T.moduleCatLeftHomologyData.i.hom.baseChange S)).map
      (T.moduleCatLeftHomologyData.π.hom.baseChange S)).map
        (tensorQuotientHomologyEquiv hf T).toLinearMap =
    ((P.comap (NativeScalarExtension.tensorEquiv (S:=S) T.X₂).toLinearMap).comap
      (T.map (ModuleCat.extendScalars (algebraMap R S))).moduleCatLeftHomologyData.i.hom).map
        ((T.map (ModuleCat.extendScalars (algebraMap R S))).moduleCatLeftHomologyData.π ≫
          (T.map (ModuleCat.extendScalars (algebraMap R S))).moduleCatHomologyIso.inv).hom := by
  letI := extendScalars_preservesHomology (algebraMap R S) hf
  let U := T.map (ModuleCat.extendScalars (algebraMap R S))
  have hq : (tensorQuotientHomologyEquiv hf T).toLinearMap.comp
      (T.moduleCatLeftHomologyData.π.hom.baseChange S) =
    (U.moduleCatLeftHomologyData.π ≫ U.moduleCatHomologyIso.inv).hom.comp
      (tensorCyclesEquiv hf T).toLinearMap := by
    apply LinearMap.ext
    exact tensorQuotientHomologyEquiv_projection hf T
  rw [← Submodule.map_comp]
  have hmap := congrArg (fun q =>
    (P.comap (T.moduleCatLeftHomologyData.i.hom.baseChange S)).map q) hq
  exact hmap.trans (by
    rw [Submodule.map_comp,tensorCyclesEquiv_subspace hf T P])

end CodexAIGC.MixedHodge.ShortComplexScalarCycles