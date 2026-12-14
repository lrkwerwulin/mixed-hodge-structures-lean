import CodexAIGCGenericWeightedScalarQuasiIso
import CodexAIGCNativeScalarCounitTensor
import CodexAIGCBoundedWeightedRestriction

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
open scoped TensorProduct
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

def scalarWeightedCounit (D : BoundedWeightedCochain ℂ) :
    scalarComplex (restrict (algebraMap K ℂ) D) ⟶ D where
  chainMap := coefficientCounit (algebraMap K ℂ) (forget.obj D)
  weight_preserves := by
    intro i a
    rintro y ⟨x,hx,rfl⟩
    let M := (ModuleCat.restrictScalars (algebraMap K ℂ)).obj (D.weighted.complex.X i)
    let e := NativeScalarExtension.tensorEquiv (S:=ℂ) M
    let c := (ModuleCat.extendRestrictScalarsAdj (algebraMap K ℂ)).counit.app (D.weighted.complex.X i)
    let L := c.hom.comp e.symm.toLinearMap
    have hspan : (((restrict (algebraMap K ℂ) D).weighted.weight i).step a).baseChange ℂ ≤
        ((D.weighted.weight i).step a).comap L := by
      rw [Submodule.baseChange_eq_span]
      apply Submodule.span_le.mpr
      rintro z ⟨v,hv,rfl⟩
      change c (e.symm ((1:ℂ) ⊗ₜ[K] v)) ∈ (D.weighted.weight i).step a
      rw [NativeScalarExtension.counit_tensorEquiv_symm_tmul]
      simp only [one_smul]
      exact hv
    have hv := hspan hx
    change c (e.symm (e x)) ∈ (D.weighted.weight i).step a at hv
    rw [LinearEquiv.symm_apply_apply] at hv
    change (((ModuleCat.extendRestrictScalarsAdj (algebraMap K ℂ)).homEquiv _ _).symm (𝟙 _)) x ∈ (D.weighted.weight i).step a
    simp only [Adjunction.homEquiv_symm_id]
    exact hv

end CodexAIGC.MixedHodge.BoundedWeightedCochain