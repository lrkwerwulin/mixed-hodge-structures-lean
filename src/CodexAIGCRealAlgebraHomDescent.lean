import CodexAIGCGeneralComplexRealDescentNaturality
import Mathlib.RingTheory.TensorProduct.Maps

/-! Effective descent of algebra homomorphisms between genuine scalar
extensions of arbitrary commutative real algebras. Nilpotents and
infinite-dimensional algebras are permitted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
universe u v
namespace CodexAIGC.MixedHodge.RealAlgebraHomDescent
open RealComplexification
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
  [Algebra ℝ A] [Algebra ℝ B]

def scalarExtend (f : A →ₐ[ℝ] B) : Carrier A →ₐ[ℂ] Carrier B :=
  Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) f

@[simp] theorem scalarExtend_tmul (f : A →ₐ[ℝ] B) (z : ℂ) (a : A) :
    scalarExtend f (z ⊗ₜ[ℝ] a) = z ⊗ₜ[ℝ] f a := rfl

def Compatible (F : Carrier A →ₐ[ℂ] Carrier B) : Prop :=
  ∀ x, F (conj x) = conj (F x)

theorem scalarExtend_compatible (f : A →ₐ[ℝ] B) : Compatible (scalarExtend f) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z a => simp only [conj_tmul,scalarExtend_tmul]

def descend (F : Carrier A →ₐ[ℂ] Carrier B) (hF : Compatible F) : A →ₐ[ℝ] B where
  toFun := descentLinear F.toLinearMap
  map_zero' := map_zero (descentLinear F.toLinearMap)
  map_add' := map_add (descentLinear F.toLinearMap)
  map_one' := by
    apply realEmbedding_injective
    rw [realEmbedding_descentLinear F.toLinearMap hF]
    change F ((Algebra.TensorProduct.includeRight : A →ₐ[ℝ] Carrier A) 1) =
      (Algebra.TensorProduct.includeRight : B →ₐ[ℝ] Carrier B) 1
    rw [map_one,map_one,map_one]
  map_mul' a b := by
    apply realEmbedding_injective
    rw [realEmbedding_descentLinear F.toLinearMap hF]
    change F ((Algebra.TensorProduct.includeRight : A →ₐ[ℝ] Carrier A) (a*b)) =
      (Algebra.TensorProduct.includeRight : B →ₐ[ℝ] Carrier B)
        (descentLinear F.toLinearMap a * descentLinear F.toLinearMap b)
    rw [map_mul,map_mul,map_mul]
    exact congrArg₂ (· * ·)
      (realEmbedding_descentLinear F.toLinearMap hF a).symm
      (realEmbedding_descentLinear F.toLinearMap hF b).symm
  commutes' r := by
    apply realEmbedding_injective
    rw [realEmbedding_descentLinear F.toLinearMap hF]
    change F ((Algebra.TensorProduct.includeRight : A →ₐ[ℝ] Carrier A) (algebraMap ℝ A r)) =
      (Algebra.TensorProduct.includeRight : B →ₐ[ℝ] Carrier B) (algebraMap ℝ B r)
    rw [AlgHom.commutes,AlgHom.commutes]
    exact (F.restrictScalars ℝ).commutes r

@[simp] theorem descend_embedding (F : Carrier A →ₐ[ℂ] Carrier B)
    (hF : Compatible F) (a : A) :
    realEmbedding B (descend F hF a) = F (realEmbedding A a) :=
  realEmbedding_descentLinear F.toLinearMap hF a

theorem scalarExtend_descend (F : Carrier A →ₐ[ℂ] Carrier B) (hF : Compatible F) :
    scalarExtend (descend F hF) = F := by
  apply AlgHom.toLinearMap_injective
  change (descentLinear F.toLinearMap).baseChange ℂ = F.toLinearMap
  exact descentLinear_baseChange F.toLinearMap hF

theorem descend_scalarExtend (f : A →ₐ[ℝ] B) :
    descend (scalarExtend f) (scalarExtend_compatible f) = f := by
  ext a
  apply realEmbedding_injective
  rw [descend_embedding]
  rfl

def homEquiv : (A →ₐ[ℝ] B) ≃
    {F : Carrier A →ₐ[ℂ] Carrier B // Compatible F} where
  toFun f := ⟨scalarExtend f,scalarExtend_compatible f⟩
  invFun F := descend F.val F.property
  left_inv := descend_scalarExtend
  right_inv F := Subtype.ext (scalarExtend_descend F.val F.property)

end CodexAIGC.MixedHodge.RealAlgebraHomDescent


