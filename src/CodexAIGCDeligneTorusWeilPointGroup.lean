import CodexAIGCDeligneTorusWeilPointMultiplication

/-! Arbitrary-target real coordinate points form their genuine Hopf
convolution group. The inverse is composition with the actual antipode;
the target algebra need not carry a coalgebra or bialgebra structure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct RingTheory.LinearMap
open WithConv
universe u
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus
variable (B : Type u) [CommRing B] [Algebra ℝ B]

def realCoordinatePointInverse (f : WithConv (realCoordinates →ₐ[ℝ] B)) :
    WithConv (realCoordinates →ₐ[ℝ] B) :=
  toConv (f.ofConv.comp (HopfAlgebra.antipodeAlgHom ℝ realCoordinates))

theorem realCoordinatePointInverse_mul (f : WithConv (realCoordinates →ₐ[ℝ] B)) :
    realCoordinatePointInverse B f * f = 1 := by
  have H : (Algebra.TensorProduct.lmul' ℝ).comp
      (Algebra.TensorProduct.map f.ofConv f.ofConv) =
      f.ofConv.comp (Algebra.TensorProduct.lmul' ℝ) := by
    apply AlgHom.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a b => simp
  trans toConv (((Algebra.TensorProduct.lmul' ℝ).comp
    (Algebra.TensorProduct.map f.ofConv f.ofConv)).comp
      ((Algebra.TensorProduct.map
        (HopfAlgebra.antipodeAlgHom ℝ realCoordinates) (AlgHom.id ℝ realCoordinates)).comp
          (Bialgebra.comulAlgHom ℝ realCoordinates)))
  · rw [AlgHom.comp_assoc,
      ←AlgHom.comp_assoc (Algebra.TensorProduct.map f.ofConv f.ofConv),
      ←Algebra.TensorProduct.map_comp]
    rfl
  rw [H,AlgHom.comp_assoc,WithConv.ext_iff,←AlgHom.toLinearMap_injective.eq_iff]
  change f.ofConv.toLinearMap.comp
    (toConv (HopfAlgebra.antipode ℝ (A := realCoordinates)) *
      toConv LinearMap.id).ofConv =
    ofConv (1 : WithConv (realCoordinates →ₗ[ℝ] B))
  rw [LinearMap.antipode_mul_id]
  apply LinearMap.ext
  intro a
  simp

instance realCoordinatePointsInv : Inv (WithConv (realCoordinates →ₐ[ℝ] B)) where
  inv := realCoordinatePointInverse B

instance realCoordinatePointsGroup : Group (WithConv (realCoordinates →ₐ[ℝ] B)) where
  inv_mul_cancel := realCoordinatePointInverse_mul B

theorem weilRestrictionPointMulEquiv_inverse (f : WithConv (realCoordinates →ₐ[ℝ] B)) :
    weilRestrictionPointMulEquiv B (realCoordinatePointInverse B f) =
      (weilRestrictionPointMulEquiv B f)⁻¹ :=
  map_inv (weilRestrictionPointMulEquiv B) f

theorem weilRestrictionPointMulEquiv_one :
    weilRestrictionPointMulEquiv B 1 = 1 := map_one (weilRestrictionPointMulEquiv B)

end CodexAIGC.MixedHodge.ComplexDeligneTorus
