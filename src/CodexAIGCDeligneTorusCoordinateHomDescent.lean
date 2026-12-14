import CodexAIGCDeligneTorusTargetConjugation
import CodexAIGCDeligneTorusRealCoordinates

/-! Homomorphisms from the actual fixed real coordinate algebra are
exactly native complex Laurent homomorphisms satisfying the canonical
coefficient-conjugation/index-swap descent square, over arbitrary real
target algebras. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
universe u
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus
variable (B : Type u) [CommRing B] [Algebra ℝ B]

theorem realCoordinatesComplexificationEquiv_conjugation
    (x : RealComplexification.Carrier realCoordinates) :
    realCoordinatesComplexificationEquiv (RealComplexification.conj x) =
      coordinateConjugation (realCoordinatesComplexificationEquiv x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z a =>
    rw [RealComplexification.conj_tmul,realCoordinatesComplexificationEquiv_tmul,
      realCoordinatesComplexificationEquiv_tmul,coordinateConjugation_smul,a.property]

theorem realCoordinatesComplexificationEquiv_symm_conjugation (a : CoordinateAlgebra) :
    realCoordinatesComplexificationEquiv.symm (coordinateConjugation a) =
      RealComplexification.conj (realCoordinatesComplexificationEquiv.symm a) := by
  apply realCoordinatesComplexificationEquiv.injective
  rw [AlgEquiv.apply_symm_apply,realCoordinatesComplexificationEquiv_conjugation,
    AlgEquiv.apply_symm_apply]

def NativeAlgebraDescends (F : CoordinateAlgebra →ₐ[ℂ] RealComplexification.Carrier B) : Prop :=
  ∀ a, F (coordinateConjugation a) = RealComplexification.conj (F a)

def nativeCompatibleHomEquiv :
    {F : RealComplexification.Carrier realCoordinates →ₐ[ℂ] RealComplexification.Carrier B //
      RealAlgebraHomDescent.Compatible F} ≃
    {F : CoordinateAlgebra →ₐ[ℂ] RealComplexification.Carrier B // NativeAlgebraDescends B F} where
  toFun F := ⟨F.val.comp realCoordinatesComplexificationEquiv.symm.toAlgHom,by
    intro a
    change F.val (realCoordinatesComplexificationEquiv.symm (coordinateConjugation a)) = _
    rw [realCoordinatesComplexificationEquiv_symm_conjugation,F.property]
    rfl⟩
  invFun F := ⟨F.val.comp realCoordinatesComplexificationEquiv.toAlgHom,by
    intro x
    change F.val (realCoordinatesComplexificationEquiv (RealComplexification.conj x)) = _
    rw [realCoordinatesComplexificationEquiv_conjugation,F.property]
    rfl⟩
  left_inv F := by
    apply Subtype.ext
    apply AlgHom.ext
    intro x
    change F.val (realCoordinatesComplexificationEquiv.symm
      (realCoordinatesComplexificationEquiv x)) = F.val x
    rw [AlgEquiv.symm_apply_apply]
  right_inv F := by
    apply Subtype.ext
    apply AlgHom.ext
    intro a
    change F.val (realCoordinatesComplexificationEquiv
      (realCoordinatesComplexificationEquiv.symm a)) = F.val a
    rw [AlgEquiv.apply_symm_apply]

def realCoordinateHomNativeEquiv : (realCoordinates →ₐ[ℝ] B) ≃
    {F : CoordinateAlgebra →ₐ[ℂ] RealComplexification.Carrier B // NativeAlgebraDescends B F} :=
  RealAlgebraHomDescent.homEquiv.trans (nativeCompatibleHomEquiv B)

end CodexAIGC.MixedHodge.ComplexDeligneTorus
