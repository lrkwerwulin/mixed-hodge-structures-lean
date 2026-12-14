import CodexAIGCPetersSteenbrinkCh04Sec04LogDifferentials

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open TopologicalSpace
open scoped TensorProduct
namespace CodexAIGC.LogDifferentialScalarAction
open MixedHodge.PetersSteenbrink.Ch04

theorem coefficient_add (X : AnalyticManifold) (V : Opens X.space) (p : ℕ)
    (f : HolomorphicFunction X V) (a b : HolomorphicForm X V p) :
    coefficientFormMultiply X V p f (a+b) =
      coefficientFormMultiply X V p f a + coefficientFormMultiply X V p f b := by
  letI := holomorphicFormModuleFunctions X V p
  letI : SMul (HolomorphicFunction X V) (HolomorphicForm X V p) :=
    ⟨coefficientFormMultiply X V p⟩
  exact smul_add f a b

theorem coefficient_smul (X : AnalyticManifold) (V : Opens X.space) (p : ℕ)
    (f : HolomorphicFunction X V) (r : ℂ) (a : HolomorphicForm X V p) :
    coefficientFormMultiply X V p f (r • a) = r • coefficientFormMultiply X V p f a := by
  letI := holomorphicFormModuleFunctions X V p
  letI : SMul (HolomorphicFunction X V) (HolomorphicForm X V p) :=
    ⟨coefficientFormMultiply X V p⟩
  letI : IsScalarTower ℂ (HolomorphicFunction X V) (HolomorphicForm X V p) :=
    HolomorphicScalarTower.scalarTower X V p
  exact smul_algebra_smul_comm (R := ℂ) (A := HolomorphicFunction X V)
    (M := HolomorphicForm X V p) r f a

def integerMultiplication (X : AnalyticManifold) (V : Opens X.space)
    (f : HolomorphicFunction X V) : HolomorphicFunction X V →ₗ[ℤ] HolomorphicFunction X V where
  toFun g := f*g
  map_add' := fun g h => mul_add f g h
  map_smul' := fun n g => mul_smul_comm n f g

def tensorMap {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) (f : HolomorphicFunction X V) :
    (HolomorphicFunction X V ⊗[ℤ] DivisorialGroupRaw D V) →ₗ[ℂ]
      (HolomorphicFunction X V ⊗[ℤ] DivisorialGroupRaw D V) :=
  TensorProduct.AlgebraTensorModule.map (LinearMap.mul ℂ (HolomorphicFunction X V) f)
    (LinearMap.id : DivisorialGroupRaw D V →ₗ[ℤ] DivisorialGroupRaw D V)

theorem tensorMap_eq {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) (f : HolomorphicFunction X V) :
    (tensorMap D V f).restrictScalars ℤ = TensorProduct.map (integerMultiplication X V f)
      (LinearMap.id : DivisorialGroupRaw D V →ₗ[ℤ] DivisorialGroupRaw D V) := by
  apply TensorProduct.ext'
  intro a g
  rfl

theorem tensor_smul {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) (f : HolomorphicFunction X V) (r : ℂ)
    (t : HolomorphicFunction X V ⊗[ℤ] DivisorialGroupRaw D V) :
    TensorProduct.map (integerMultiplication X V f)
      (LinearMap.id : DivisorialGroupRaw D V →ₗ[ℤ] DivisorialGroupRaw D V) (r • t) =
        r • TensorProduct.map (integerMultiplication X V f)
          (LinearMap.id : DivisorialGroupRaw D V →ₗ[ℤ] DivisorialGroupRaw D V) t := by
  rw [← tensorMap_eq D V f]
  exact (tensorMap D V f).map_smul r t

end CodexAIGC.LogDifferentialScalarAction
