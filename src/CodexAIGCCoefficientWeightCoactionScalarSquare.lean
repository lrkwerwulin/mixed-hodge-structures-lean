import CodexAIGCCoefficientWeightCharacterRealification

/-! Canonical scalar-extension square of the original coefficient Gm
coaction. Its target uses the actual complexified real carrier, and the
comparison is constructed by the balanced tensor universal property. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
universe u v
namespace CodexAIGC.MixedHodge.CoefficientWeightScalarSquare
variable (R : Type u) [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ]
  (V : Type v) [AddCommGroup V] [Module R V]

abbrev NativeTarget := AddMonoidAlgebra ℂ ℤ ⊗[ℂ]
  RealComplexification.Carrier (CoefficientRealification.Carrier R V)

def coordinateMap : AddMonoidAlgebra R ℤ →ₐ[R] AddMonoidAlgebra ℂ ℤ :=
  AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId R ℂ)

def carrierEmbedding : V →ₗ[R]
    RealComplexification.Carrier (CoefficientRealification.Carrier R V) :=
  ((RealComplexification.realEmbedding (CoefficientRealification.Carrier R V)).restrictScalars R).comp
    (TensorProduct.mk R ℝ V 1)

def tensorMap : AddMonoidAlgebra R ℤ ⊗[R] V →ₗ[R] NativeTarget R V :=
  TensorProduct.lift (LinearMap.mk₂ R
    (fun a v => coordinateMap R a ⊗ₜ[ℂ] carrierEmbedding R V v)
    (by intros; simp only [map_add,TensorProduct.add_tmul])
    (by
      intro c a v
      have ha : coordinateMap R (c • a) = c • coordinateMap R a :=
        (coordinateMap R).toLinearMap.map_smul c a
      rw [ha,TensorProduct.smul_tmul'])
    (by intros; simp only [map_add,TensorProduct.tmul_add])
    (by intros; simp only [map_smul,TensorProduct.tmul_smul]))

def scalarTensorComparison :
    ℝ ⊗[R] (AddMonoidAlgebra R ℤ ⊗[R] V) →ₗ[ℝ] NativeTarget R V :=
  TensorProduct.AlgebraTensorModule.lift (LinearMap.mk₂' ℝ R
    (fun r t => r • tensorMap R V t)
    (by intros; exact add_smul _ _ _)
    (by intros; simp only [smul_eq_mul,mul_smul])
    (by intros; simp only [map_add,smul_add])
    (by
      intro c r t
      rw [(tensorMap R V).map_smul]
      exact smul_comm r c _))

theorem scalarTensorComparison_tmul (r : ℝ) (a : AddMonoidAlgebra R ℤ) (v : V) :
    scalarTensorComparison R V (r ⊗ₜ[R] (a ⊗ₜ[R] v)) =
      r • (coordinateMap R a ⊗ₜ[ℂ] carrierEmbedding R V v) := rfl

theorem original_coaction_scalar_square (k : ℤ)
    (x : CoefficientRealification.Carrier R V) :
    scalarTensorComparison R V
      (((coefficientWeightCharacterComodule R V k).coaction.baseChange ℝ) x) =
    coefficientWeightCharacter ℂ k ⊗ₜ[ℂ]
      RealComplexification.realEmbedding (CoefficientRealification.Carrier R V) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero,TensorProduct.tmul_zero]
  | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,hx,hy]
  | tmul r v =>
    rw [LinearMap.baseChange_tmul]
    change scalarTensorComparison R V
      (r ⊗ₜ[R] (coefficientWeightCharacter R k ⊗ₜ[R] v)) = _
    rw [scalarTensorComparison_tmul]
    simp only [coordinateMap,coefficientWeightCharacter,AddMonoidAlgebra.mapAlgHom_single,
      map_one,carrierEmbedding,LinearMap.comp_apply]
    change r • (Finsupp.single (-k) (1 : ℂ) ⊗ₜ[ℂ]
      RealComplexification.realEmbedding _ (1 ⊗ₜ[R] v)) =
      Finsupp.single (-k) (1 : ℂ) ⊗ₜ[ℂ]
        RealComplexification.realEmbedding _ (r ⊗ₜ[R] v)
    rw [←TensorProduct.tmul_smul]
    congr 1
    rw [←map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

end CodexAIGC.MixedHodge.CoefficientWeightScalarSquare
