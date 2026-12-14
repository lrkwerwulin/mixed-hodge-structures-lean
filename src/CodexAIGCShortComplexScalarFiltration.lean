import CodexAIGCShortComplexScalarCycles

/-! Prepared and unverified: genuine cycle/quotient filtration comparison
for an arbitrary flat scalar extension, with a freely chosen ambient scalar
subspace. No Hodge purity, differential strictness, or output F square is
assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.ShortComplexScalarCycles
open CategoryTheory Comparison
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  (hf : (algebraMap R S).Flat) (T : ShortComplex (ModuleCat R))

def tensorCyclesEquiv :
    letI := extendScalars_preservesHomology (algebraMap R S) hf
    S ⊗[R] T.moduleCatLeftHomologyData.K ≃ₗ[S]
      (T.map (ModuleCat.extendScalars (algebraMap R S))).moduleCatLeftHomologyData.K := by
  letI := extendScalars_preservesHomology (algebraMap R S) hf
  exact (NativeScalarExtension.tensorEquiv (S:=S) T.moduleCatLeftHomologyData.K).symm.trans
    (scalarCyclesIso (algebraMap R S) hf T).toLinearEquiv

def tensorQuotientHomologyEquiv :
    letI := extendScalars_preservesHomology (algebraMap R S) hf
    S ⊗[R] T.moduleCatLeftHomologyData.H ≃ₗ[S]
      (T.map (ModuleCat.extendScalars (algebraMap R S))).homology := by
  letI := extendScalars_preservesHomology (algebraMap R S) hf
  exact (NativeScalarExtension.tensorEquiv (S:=S) T.moduleCatLeftHomologyData.H).symm.trans
    (scalarQuotientHomologyIso (algebraMap R S) hf T).toLinearEquiv

theorem tensorCyclesEquiv_embedding (x : S ⊗[R] T.moduleCatLeftHomologyData.K) :
    letI := extendScalars_preservesHomology (algebraMap R S) hf
    NativeScalarExtension.tensorEquiv (S:=S) T.X₂
      ((T.map (ModuleCat.extendScalars (algebraMap R S))).moduleCatLeftHomologyData.i.hom
        (tensorCyclesEquiv hf T x)) =
      (T.moduleCatLeftHomologyData.i.hom.baseChange S) x := by
  letI := extendScalars_preservesHomology (algebraMap R S) hf
  let u := NativeScalarExtension.tensorEquiv (S:=S) T.moduleCatLeftHomologyData.K
  have h := congrArg (fun q => q.hom (u.symm x))
    (scalarCyclesIso_embedding (algebraMap R S) hf T)
  have hn := NativeScalarExtension.tensorEquiv_naturality (S:=S)
    T.moduleCatLeftHomologyData.i (u.symm x)
  change (NativeScalarExtension.tensorEquiv (S:=S) T.X₂)
    (((ModuleCat.extendScalars (algebraMap R S)).map T.moduleCatLeftHomologyData.i).hom
      (u.symm x)) = (T.moduleCatLeftHomologyData.i.hom.baseChange S) (u (u.symm x)) at hn
  rw [LinearEquiv.apply_symm_apply] at hn
  exact (congrArg (NativeScalarExtension.tensorEquiv (S:=S) T.X₂) h).trans hn

theorem tensorQuotientHomologyEquiv_projection
    (x : S ⊗[R] T.moduleCatLeftHomologyData.K) :
    letI := extendScalars_preservesHomology (algebraMap R S) hf
    tensorQuotientHomologyEquiv hf T (T.moduleCatLeftHomologyData.π.hom.baseChange S x) =
      (T.map (ModuleCat.extendScalars (algebraMap R S))).moduleCatHomologyIso.inv.hom
        ((T.map (ModuleCat.extendScalars (algebraMap R S))).moduleCatLeftHomologyData.π.hom
          (tensorCyclesEquiv hf T x)) := by
  letI := extendScalars_preservesHomology (algebraMap R S) hf
  let u := NativeScalarExtension.tensorEquiv (S:=S) T.moduleCatLeftHomologyData.K
  let v := NativeScalarExtension.tensorEquiv (S:=S) T.moduleCatLeftHomologyData.H
  have h := congrArg (fun q => q.hom (u.symm x))
    (scalarQuotientHomologyIso_projection (algebraMap R S) hf T)
  have hn := NativeScalarExtension.tensorEquiv_naturality (S:=S)
    T.moduleCatLeftHomologyData.π (u.symm x)
  change v (((ModuleCat.extendScalars (algebraMap R S)).map T.moduleCatLeftHomologyData.π).hom
    (u.symm x)) = (T.moduleCatLeftHomologyData.π.hom.baseChange S) (u (u.symm x)) at hn
  rw [LinearEquiv.apply_symm_apply] at hn
  have hnv : ((ModuleCat.extendScalars (algebraMap R S)).map T.moduleCatLeftHomologyData.π).hom
      (u.symm x) = v.symm (T.moduleCatLeftHomologyData.π.hom.baseChange S x) := by
    apply v.injective
    rw [LinearEquiv.apply_symm_apply]
    exact hn
  exact (congrArg (scalarQuotientHomologyIso (algebraMap R S) hf T).hom.hom hnv).symm.trans h

end CodexAIGC.MixedHodge.ShortComplexScalarCycles