import CodexAIGCContinuousCircleQuotientKernel
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.ContinuousCircleSheafSequence

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
  MixedHodge.NativeModuleSheaves

variable (X : TopCat)

open ContinuousCircleQuotientKernel

local notation "q" => ContinuousFunctionsModule.map X ContinuousCircleQuotient.quotient

theorem inclusion_injective (U : (Opens X)ᵒᵖ) :
    Function.Injective ((integerInclusion X).hom.app U).hom := by
  intro a b h
  change LocallyConstant U.unop ℤ at a b
  apply LocallyConstant.ext
  intro z
  exact Int.cast_injective (α := ℝ)
    (congrArg (fun v : C(U.unop, ℝ) => v z) h)

theorem sections_exact (U : (Opens X)ᵒᵖ) :
    Function.Exact ((integerInclusion X).hom.app U).hom ((q).hom.app U).hom := by
  intro b
  change ((q).hom.app U).hom b = 0 ↔ ∃ a, ((integerInclusion X).hom.app U).hom a = b
  constructor
  · intro h
    change C(U.unop, ℝ) at b
    have hzero (z : U.unop) : ContinuousCircleQuotient.quotient (b z) = 0 :=
      congrArg (fun v : C(U.unop, AddCircle (1 : ℝ)) => v z) h
    obtain ⟨a, ha, _⟩ := existsUnique_integer_lift b hzero
    exact ⟨a, ContinuousMap.ext ha⟩
  · rintro ⟨a, rfl⟩
    exact congrArg (fun f => f.hom.app U a) (comp_zero X)

/-- The actual inclusion of locally constant integer functions is the
kernel of the local real-to-circle quotient in the chapter's sheaf category. -/
def kernel :
    IsLimit (KernelFork.ofι (integerInclusion X) (comp_zero X)) := by
  let J := Opens.grothendieckTopology X
  let F := sheafToPresheaf J (ModuleCat ℤ)
  let c := KernelFork.ofι (integerInclusion X) (comp_zero X)
  apply isLimitOfReflects F
  apply (c.isLimitMapConeEquiv F).2
  let P := c.map F
  refine evaluationJointlyReflectsLimits P (fun U => ?_)
  let E := (evaluation (Opens X)ᵒᵖ (ModuleCat ℤ)).obj U
  apply (P.isLimitMapConeEquiv E).2
  exact ModuleCat.isLimitKernelFork ((integerInclusion X).hom.app U) ((q).hom.app U)
    (sections_exact X U) (inclusion_injective X U)

def sequence : ShortComplex (ModuleSheaf ℤ X) :=
  ShortComplex.mk (integerInclusion X) q (comp_zero X)

theorem shortExact : (sequence X).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel (sequence X) (kernel X)
  mono_f := mono_of_isLimit_fork (kernel X)
  epi_g := ContinuousCircleQuotient.epi X

#print axioms shortExact

end CodexAIGC.ContinuousCircleSheafSequence
