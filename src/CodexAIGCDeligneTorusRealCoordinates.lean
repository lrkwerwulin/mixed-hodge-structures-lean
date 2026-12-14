import CodexAIGCDeligneTorusCoactionConjugation
import CodexAIGCGeneralComplexRealDescentEquiv
import Mathlib.RingTheory.TensorProduct.Maps

/-! The actual real coordinate subalgebra fixed by coefficient conjugation
and exchange of the two Laurent variables, together with its canonical
complex algebra scalar-extension comparison. No Hopf coproduct descent
or full Weil-restriction representation theorem is asserted here. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus

def coordinateDescentData : GeneralComplexRealDescent.Data CoordinateAlgebra where
  involution := coordinateConjugationLinear
  involutive := coordinateConjugation_involutive

/-- The genuine fixed real coordinate subalgebra, retaining actual
coordinate-algebra multiplication and the actual real scalar embedding. -/
def realCoordinates : Subalgebra ℝ CoordinateAlgebra where
  carrier := {f | coordinateConjugation f = f}
  zero_mem' := map_zero coordinateConjugation
  one_mem' := map_one coordinateConjugation
  add_mem' hx hy := by
    change coordinateConjugation _ = _
    change coordinateConjugation _ = _ at hx hy
    simp only [map_add,hx,hy]
  mul_mem' hx hy := by
    change coordinateConjugation _ = _
    change coordinateConjugation _ = _ at hx hy
    simp only [map_mul,hx,hy]
  algebraMap_mem' r := coordinateConjugation.commutes r

@[simp] theorem mem_realCoordinates (f : CoordinateAlgebra) :
    f ∈ realCoordinates ↔ coordinateConjugation f = f := Iff.rfl

/-- Identity on actual fixed elements; the two structures differ only in
whether their inherited multiplication is included in the bundled data. -/
def fixedCoordinateCarrierEquiv :
    coordinateDescentData.fixedSubspace ≃ₗ[ℝ] realCoordinates where
  toFun a := ⟨a.val,a.property⟩
  invFun a := ⟨a.val,a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Actual algebra tensor universal property, rather than a linear
comparison merely annotated with an algebra-equivalence type. -/
def realCoordinatesComplexificationMap : ℂ ⊗[ℝ] realCoordinates →ₐ[ℂ] CoordinateAlgebra :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ CoordinateAlgebra)
    realCoordinates.val (fun _ _ => Commute.all _ _)

@[simp] theorem realCoordinatesComplexificationMap_tmul (z : ℂ) (a : realCoordinates) :
    realCoordinatesComplexificationMap (z ⊗ₜ[ℝ] a) = z • (a : CoordinateAlgebra) := by
  simp [realCoordinatesComplexificationMap, Algebra.smul_def]

/-- The independently constructed effective-descent linear comparison. -/
def realCoordinatesComplexificationLinearEquiv :
    ℂ ⊗[ℝ] realCoordinates ≃ₗ[ℂ] CoordinateAlgebra :=
  (fixedCoordinateCarrierEquiv.symm.baseChange ℝ ℂ).trans
    coordinateDescentData.complexificationEquiv

theorem realCoordinatesComplexificationMap_linear :
    realCoordinatesComplexificationMap.toLinearMap =
      realCoordinatesComplexificationLinearEquiv.toLinearMap := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z a =>
    change realCoordinatesComplexificationMap (z ⊗ₜ[ℝ] a) =
      realCoordinatesComplexificationLinearEquiv (z ⊗ₜ[ℝ] a)
    rw [realCoordinatesComplexificationMap_tmul]
    simp only [realCoordinatesComplexificationLinearEquiv, LinearEquiv.trans_apply,
      LinearEquiv.baseChange_tmul, GeneralComplexRealDescent.Data.complexificationEquiv_tmul]
    rfl

/-- The canonical scalar-extension map is an actual complex algebra
isomorphism. Multiplication and unit preservation come from the algebra
tensor lift; its bijectivity comes from effective conjugation descent. -/
def realCoordinatesComplexificationEquiv :
    ℂ ⊗[ℝ] realCoordinates ≃ₐ[ℂ] CoordinateAlgebra :=
  AlgEquiv.ofBijective realCoordinatesComplexificationMap (by
    change Function.Bijective realCoordinatesComplexificationMap.toLinearMap
    rw [realCoordinatesComplexificationMap_linear]
    exact realCoordinatesComplexificationLinearEquiv.bijective)

@[simp] theorem realCoordinatesComplexificationEquiv_tmul (z : ℂ) (a : realCoordinates) :
    realCoordinatesComplexificationEquiv (z ⊗ₜ[ℝ] a) = z • (a : CoordinateAlgebra) :=
  realCoordinatesComplexificationMap_tmul z a

end CodexAIGC.MixedHodge.ComplexDeligneTorus