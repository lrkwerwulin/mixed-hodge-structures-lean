import CodexAIGCRationalizedMixedHom
import CodexAIGCRationalizedMixedTensorMorphisms
import CodexAIGCCoefficientHomScalarComparison
import CodexAIGCFieldMixedHomEvaluation
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge
variable {R : Subring ℝ} [IsNoetherianRing R]
  {K : Type*} [Field K] [Algebra R K] [Algebra K ℝ]
  [IsScalarTower R K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [IsScalarTower R K ℂ] {e : K ≃ₐ[R] R ⊗[ℤ] ℚ}
variable {V U : Type*} [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]

@[implicit_reducible] private def fieldCarrierAddGroup {M : Type*} [g : AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (_ : FieldMixedHodgeStructure K M) : AddCommGroup M := g

@[implicit_reducible] private def fieldCarrierModule {M : Type*} [AddCommGroup M] [m : Module K M]
    [FiniteDimensional K M] (_ : FieldMixedHodgeStructure K M) : Module K M := m
def retainedHomEvaluation : (V →ₗ[R] U) ⊗[R] V →ₗ[R] U :=
  TensorProduct.lift (LinearMap.id : (V →ₗ[R] U) →ₗ[R] V →ₗ[R] U)

/-- Actual evaluation on the retained original coefficient modules. -/
def RationalizedCoefficientMixedHodgeStructure.homEvaluation
    (H : RationalizedCoefficientMixedHodgeStructure R K e V)
    (G : RationalizedCoefficientMixedHodgeStructure R K e U) :
    RationalizedCoefficientMixedHodgeMorphism ((H.hom G).tensor H) G := by
  letI : Module.FinitePresentation R V := Module.finitePresentation_of_finite R V
  let eh := Coefficient.fieldHomBaseChangeEquiv (R := R) (K := K) (V := V) (U := U)
  let J := H.fieldHodge.hom G.fieldHodge
  letI : AddCommGroup ((K ⊗[R] V) →ₗ[K] K ⊗[R] U) := fieldCarrierAddGroup J
  letI : Module K ((K ⊗[R] V) →ₗ[K] K ⊗[R] U) := fieldCarrierModule J
  let et := retainedTensorFieldEquiv (R := R) (K := K) (V := V →ₗ[R] U) (U := V)
  let t := (H.fieldHodge.homEvaluation G.fieldHodge).comp
    (((J.transportMap eh).tensor (FieldMixedHodgeMorphism.id H.fieldHodge)).comp
      (((J.transport eh).tensor H.fieldHodge).transportMap et))
  apply RationalizedCoefficientMixedHodgeMorphism.ofFieldMap retainedHomEvaluation t
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul f v =>
      change FieldHom.fieldHomEvaluation
        (TensorProduct.map eh.toLinearMap LinearMap.id
          (et (a ⊗ₜ[R] (f ⊗ₜ[R] v)))) =
        retainedHomEvaluation.baseChange K (a ⊗ₜ[R] (f ⊗ₜ[R] v))
      rw [retainedTensorFieldEquiv_tmul, TensorProduct.map_tmul,
        FieldHom.fieldHomEvaluation_tmul]
      simp [eh, Coefficient.fieldHomBaseChangeEquiv_tmul_apply, retainedHomEvaluation]

omit [IsScalarTower R K ℂ] in
@[simp] theorem RationalizedCoefficientMixedHodgeStructure.homEvaluation_linear
    (H : RationalizedCoefficientMixedHodgeStructure R K e V)
    (G : RationalizedCoefficientMixedHodgeStructure R K e U) :
    (H.homEvaluation G).linear = retainedHomEvaluation := rfl

end CodexAIGC.MixedHodge