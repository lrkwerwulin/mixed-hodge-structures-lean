import CodexAIGCCanonicalRationalization
import CodexAIGCNativeFiniteFreeScalarDictionary
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Data.Rat.Cast.CharZero

/-! Actual: for an actual real coefficient subfield, its
literal R tensor Z Q rationalization is genuinely a free R-module of rank
one. This is a scalar statement, not a global-sections comparison. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CanonicalRationalization
variable (R : Subring ℝ) [Fact (IsField R)] [HasField R]
local instance : Field R := (Fact.out : IsField R).toField

def fieldEvaluation : Carrier R →ₐ[R] R :=
  Algebra.TensorProduct.lift (Algebra.ofId R R)
    ((Algebra.ofId ℚ R).restrictScalars ℤ) (fun _ _ => Commute.all _ _)

omit [HasField R] in
@[simp] lemma fieldEvaluation_tmul (r : R) (q : ℚ) :
    fieldEvaluation R (r ⊗ₜ[ℤ] q) = r * (q : R) := rfl

omit [HasField R] in
@[simp] lemma fieldEvaluation_algebraMap (r : R) :
    fieldEvaluation R (algebraMap R (Carrier R) r) = r := by
  exact (fieldEvaluation R).commutes r

lemma fieldEvaluation_leftInverse :
    Function.LeftInverse (algebraMap R (Carrier R)) (fieldEvaluation R) := by
  intro x
  apply realMap_injective R
  rw [(realMap R).commutes]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r q =>
    change R.subtype (r * (q : R)) = (r : ℝ) * (q : ℝ)
    rw [map_mul, map_ratCast]
    rfl
  | add x y hx hy =>
    simp only [map_add] at *
    exact congrArg₂ (fun a b : ℝ => a + b) hx hy

def fieldEquiv : Carrier R ≃ₐ[R] R :=
  AlgEquiv.ofBijective (fieldEvaluation R) ⟨
    (fieldEvaluation_leftInverse R).injective,
    fun r => ⟨algebraMap R (Carrier R) r, fieldEvaluation_algebraMap R r⟩⟩

@[simp] lemma fieldEquiv_algebraMap (r : R) :
    fieldEquiv R (algebraMap R (Carrier R) r) = r :=
  fieldEvaluation_algebraMap R r

@[simp] lemma fieldEquiv_symm_apply (r : R) :
    (fieldEquiv R).symm r = algebraMap R (Carrier R) r := by
  apply (fieldEquiv R).injective
  rw [AlgEquiv.apply_symm_apply]
  exact (fieldEquiv_algebraMap R r).symm

def fieldRankOneBasis : Module.Basis Unit R
    (NativeFiniteFreeCoefficients.scalarModule
      (algebraMap R (Carrier R))) :=
  (Module.Basis.singleton Unit R).map
    { toFun := fun r => (fieldEquiv R).symm r
      invFun := fun x => fieldEquiv R x
      left_inv := (fieldEquiv R).symm.left_inv
      right_inv := (fieldEquiv R).symm.right_inv
      map_add' := fun x y => (fieldEquiv R).symm.map_add x y
      map_smul' := by
        intro r x
        change (fieldEquiv R).symm (r * x) = algebraMap R (Carrier R) r * (fieldEquiv R).symm x
        rw [map_mul, fieldEquiv_symm_apply] }

@[simp] lemma fieldRankOneBasis_apply (i : Unit) : fieldRankOneBasis R i = (1 : Carrier R) := by
  simp only [fieldRankOneBasis, Module.Basis.map_apply, Module.Basis.singleton_apply]
  exact (fieldEquiv R).symm.map_one

end CodexAIGC.MixedHodge.CanonicalRationalization
