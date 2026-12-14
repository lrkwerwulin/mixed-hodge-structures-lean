import Mathlib.LinearAlgebra.Complex.Module
import CodexAIGCNativeScalarExtensionTensor
import CodexAIGCCoefficientCounitNaturality

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.NativeScalarExtension
open CategoryTheory
open scoped TensorProduct ChangeOfRings
variable {K : Type} [Field K] [Algebra K ℂ]

@[simp] theorem counit_tensorEquiv_symm_tmul (M : ModuleCat ℂ) (z : ℂ) (x : M) :
    ((ModuleCat.extendRestrictScalarsAdj (algebraMap K ℂ)).counit.app M)
      ((tensorEquiv (S:=ℂ) ((ModuleCat.restrictScalars (algebraMap K ℂ)).obj M)).symm
        (z ⊗ₜ[K] x)) = z • x := by
  rw [tensorEquiv_symm_tmul]
  rfl

end CodexAIGC.MixedHodge.NativeScalarExtension