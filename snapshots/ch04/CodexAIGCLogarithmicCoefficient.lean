import CodexAIGCPetersSteenbrinkCh04Sec04LogDifferentials
import Mathlib.Algebra.Algebra.Tower

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open TopologicalSpace
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.LogarithmicCoefficient

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
variable (V : Opens X.space) (p : ℕ)

/-- Multiplication by a holomorphic function on the original logarithmic forms. -/
def bilinear : HolomorphicFunction X V →ₗ[ℂ] LogarithmicForm D V p →ₗ[ℂ]
    LogarithmicForm D V p := by
  let U : Opens X.space := V ⊓ D.openComplement
  let C := HolomorphicFunction X U
  let M := HolomorphicForm X U p
  letI : Module C M := holomorphicFormModuleFunctions X U p
  letI : IsScalarTower ℂ C M := HolomorphicScalarTower.scalarTower X U p
  let val (a : LogarithmicForm D V p) : M := a.val
  let ρ : HolomorphicFunction X V →ₗ[ℂ] C := (functionRestrict X inf_le_left).toLinearMap
  let B : HolomorphicFunction X V →ₗ[ℂ] Module.End ℂ M :=
    (Algebra.lsmul (A := C) ℂ ℂ M).toLinearMap.comp ρ
  refine {
    toFun := fun f => {
      toFun := logCoefficientMultiply D V p f
      map_add' := ?_
      map_smul' := ?_ }
    map_add' := ?_
    map_smul' := ?_ }
  · intro a b
    apply Subtype.ext
    exact (B f).map_add (val a) (val b)
  · intro k a
    apply Subtype.ext
    exact (B f).map_smul k (val a)
  · intro f g
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact DFunLike.congr_fun (B.map_add f g) (val a)
  · intro k f
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact DFunLike.congr_fun (B.map_smul k f) (val a)

@[simp] theorem bilinear_apply (f : HolomorphicFunction X V) (a : LogarithmicForm D V p) :
    bilinear D V p f a = logCoefficientMultiply D V p f a := rfl

end CodexAIGC.LogarithmicCoefficient

#print axioms CodexAIGC.LogarithmicCoefficient.bilinear