import CodexAIGCGenericEOneNativeFiltration
import CodexAIGCGenericEZeroFiltration
import CodexAIGCSubmoduleStrictEquivalenceTransport
import CodexAIGCFilteredCochainSplitting

/-! Prepared, unverified transfer of actual GrW differential strictness to
its canonically equivalent E0 column. No E0 strictness is taken as input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory
variable {K : Type*} [Field K] (C : BifilteredCochainComplex K)

theorem eZeroDifferential_strict_of_graded (a : ℤ)
    (hstrict : (C.weightGradedFiltered a).DifferentialStrict) (n p : ℤ) :
    ((C.pageDirectFiltration 0 a n).step p).map
      (C.toWeightedCochainComplex.eZeroDifferential a n (n+1)) =
    (C.pageDirectFiltration 0 a (n+1)).step p ⊓
      LinearMap.range (C.toWeightedCochainComplex.eZeroDifferential a n (n+1)) := by
  let e := C.toWeightedCochainComplex.eZeroEquiv a n
  let t := C.toWeightedCochainComplex.eZeroEquiv a (n+1)
  let d := C.toWeightedCochainComplex.gradedDifferential a n (n+1)
  let d₀ := C.toWeightedCochainComplex.eZeroDifferential a n (n+1)
  let P := (BifilteredWeightSplitting.gradedHodge (C.weight n) (C.filtration n) a).step p
  let Q := (BifilteredWeightSplitting.gradedHodge (C.weight (n+1)) (C.filtration (n+1)) a).step p
  have hP : P.map e.symm.toLinearMap = (C.pageDirectFiltration 0 a n).step p := by
    rw [show P = ((C.pageDirectFiltration 0 a n).step p).map e.toLinearMap from
      (C.eZeroDirectFiltration_map a n p).symm,← Submodule.map_comp]
    have hid : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact e.symm_apply_apply x
    rw [hid,Submodule.map_id]
  have hQ : Q.map t.symm.toLinearMap = (C.pageDirectFiltration 0 a (n+1)).step p := by
    rw [show Q = ((C.pageDirectFiltration 0 a (n+1)).step p).map t.toLinearMap from
      (C.eZeroDirectFiltration_map a (n+1) p).symm,← Submodule.map_comp]
    have hid : t.symm.toLinearMap.comp t.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact t.symm_apply_apply x
    rw [hid,Submodule.map_id]
  have hc : t.symm.toLinearMap.comp d = d₀.comp e.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply t.injective
    have hh := LinearMap.congr_fun
      (C.toWeightedCochainComplex.eZeroMap_differential a n (n+1)) (e.symm x)
    change t (d₀ (e.symm x)) = d (e (e.symm x)) at hh
    rw [LinearEquiv.apply_symm_apply] at hh
    change t (t.symm (d x)) = t (d₀ (e.symm x))
    rw [LinearEquiv.apply_symm_apply]
    exact hh.symm
  have hs : P.map d = Q ⊓ LinearMap.range d :=
    (hstrict n p).trans (inf_comm _ _)
  exact FiltrationTransport.strict_map_transport e.symm t.symm d d₀ P Q
    ((C.pageDirectFiltration 0 a n).step p) ((C.pageDirectFiltration 0 a (n+1)).step p)
    hP hQ hc hs

end CodexAIGC.MixedHodge.BifilteredCochainComplex