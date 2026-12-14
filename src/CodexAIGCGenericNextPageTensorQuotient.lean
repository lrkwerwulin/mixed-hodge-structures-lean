import CodexAIGCGenericAugmentedNextPageQuotient
import CodexAIGCShortComplexScalarFiltration

/-! The actual next-page scalar square in tensor-product carriers. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S] [Algebra K S]
  (hf : (algebraMap K S).Flat)
  {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain S}
  (b : Comparison.PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict (algebraMap K S) D))

theorem augmentedNextPage_tensor_quotient_square (t : ℕ) (a n : ℤ) :
    letI := extendScalars_preservesHomology (algebraMap K S) hf
    ((augmentedSpectralPageComparison (algebraMap K S) b (t+1) a n).hom.comp
      (NativeScalarExtension.tensorEquiv (S:=S)
        (ModuleCat.of K (C.weighted.SpectralPage ((t+1)+1) a n))).symm.toLinearMap).comp
          ((C.weighted.nextPageEquiv (t+1) a n).symm.baseChange K S).toLinearMap =
    (D.weighted.nextPageHomologyIso (t+1) a n).inv.hom.comp
      ((ShortComplex.homologyMap
        (augmentedSpectralShortComparison (algebraMap K S) b t a n)).hom.comp
          (ShortComplexScalarCycles.tensorQuotientHomologyEquiv hf
            (C.weighted.pageShortComplex (t+1) a n)).toLinearMap) := by
  letI := extendScalars_preservesHomology (algebraMap K S) hf
  let E := ModuleCat.extendScalars (algebraMap K S)
  let T := C.weighted.pageShortComplex (t+1) a n
  let e := (C.weighted.nextPageEquiv (t+1) a n).symm.toModuleIso
  let u := NativeScalarExtension.tensorEquiv (S:=S) T.moduleCatLeftHomologyData.H
  let v := NativeScalarExtension.tensorEquiv (S:=S)
    (ModuleCat.of K (C.weighted.SpectralPage ((t+1)+1) a n))
  have hc := augmentedNextPage_quotient_square (algebraMap K S) hf b t a n
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hc) (u.symm x)
  have hn := NativeScalarExtension.tensorEquiv_naturality (S:=S) e.hom (u.symm x)
  change v ((E.map e.hom).hom (u.symm x)) =
    ((C.weighted.nextPageEquiv (t+1) a n).symm.baseChange K S) (u (u.symm x)) at hn
  rw [LinearEquiv.apply_symm_apply] at hn
  have he : (E.map e.hom).hom (u.symm x) =
      v.symm (((C.weighted.nextPageEquiv (t+1) a n).symm.baseChange K S) x) := by
    apply v.injective
    rw [LinearEquiv.apply_symm_apply]
    exact hn
  change (augmentedSpectralPageComparison (algebraMap K S) b (t+1) a n).hom
    ((E.map e.hom).hom (u.symm x)) = _ at hx
  rw [he] at hx
  exact hx

end CodexAIGC.MixedHodge.BoundedWeightedCochain
