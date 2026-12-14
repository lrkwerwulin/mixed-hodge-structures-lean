import CodexAIGCNativeScalarCounitTensor

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.NativeScalarExtension
open CategoryTheory
open scoped TensorProduct
variable {K : Type} [Field K] [Algebra K ℂ]

theorem moduleAdjoint_tensorEquiv_symm_tmul {M : ModuleCat K} {N : ModuleCat ℂ}
    (f : M ⟶ (ModuleCat.restrictScalars (algebraMap K ℂ)).obj N) (z : ℂ) (x : M) :
    ((ModuleCat.extendRestrictScalarsAdj (algebraMap K ℂ)).counit.app N)
      ((ModuleCat.extendScalars (algebraMap K ℂ)).map f
        ((tensorEquiv (S:=ℂ) M).symm (z ⊗ₜ[K] x))) = z • f x := by
  let T := tensorEquiv (S:=ℂ) ((ModuleCat.restrictScalars (algebraMap K ℂ)).obj N)
  have hn := tensorEquiv_naturality (S:=ℂ) f ((tensorEquiv (S:=ℂ) M).symm (z ⊗ₜ[K] x))
  have hT : T ((ModuleCat.extendScalars (algebraMap K ℂ)).map f
        ((tensorEquiv (S:=ℂ) M).symm (z ⊗ₜ[K] x))) = z ⊗ₜ[K] f x := by
    exact hn.trans ((congrArg (f.hom.baseChange ℂ)
      ((tensorEquiv (S:=ℂ) M).apply_symm_apply (z ⊗ₜ[K] x))).trans
      (LinearMap.baseChange_tmul f.hom z x))
  have he : (ModuleCat.extendScalars (algebraMap K ℂ)).map f
      ((tensorEquiv (S:=ℂ) M).symm (z ⊗ₜ[K] x)) = T.symm (z ⊗ₜ[K] f x) :=
    T.injective (hT.trans (T.apply_symm_apply (z ⊗ₜ[K] f x)).symm)
  exact (congrArg ((ModuleCat.extendRestrictScalarsAdj (algebraMap K ℂ)).counit.app N) he).trans
    (counit_tensorEquiv_symm_tmul N z (f x))

end CodexAIGC.MixedHodge.NativeScalarExtension