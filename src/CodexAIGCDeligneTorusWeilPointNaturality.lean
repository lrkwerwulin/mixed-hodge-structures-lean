import CodexAIGCDeligneTorusWeilRestrictionPoints

/-! Naturality of canonical complexification and native unit-point
recovery with respect to arbitrary homomorphisms of real target algebras. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
universe u v w
namespace CodexAIGC.MixedHodge
namespace RealAlgebraHomDescent
variable {A : Type u} {B : Type v} {D : Type w}
  [CommRing A] [CommRing B] [CommRing D]
  [Algebra ℝ A] [Algebra ℝ B] [Algebra ℝ D]

theorem scalarExtend_comp (f : A →ₐ[ℝ] B) (g : B →ₐ[ℝ] D) :
    (scalarExtend g).comp (scalarExtend f) = scalarExtend (g.comp f) := by
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z a => rfl

end RealAlgebraHomDescent
namespace ComplexDeligneTorus
variable {B : Type u} {D : Type v} [CommRing B] [CommRing D]
  [Algebra ℝ B] [Algebra ℝ D]

theorem realCoordinateHomNativeEquiv_naturality
    (f : realCoordinates →ₐ[ℝ] B) (g : B →ₐ[ℝ] D) :
    (realCoordinateHomNativeEquiv D (g.comp f)).val =
      (RealAlgebraHomDescent.scalarExtend g).comp
        (realCoordinateHomNativeEquiv B f).val := by
  change (RealAlgebraHomDescent.scalarExtend (g.comp f)).comp
      realCoordinatesComplexificationEquiv.symm.toAlgHom =
    (RealAlgebraHomDescent.scalarExtend g).comp
      ((RealAlgebraHomDescent.scalarExtend f).comp
        realCoordinatesComplexificationEquiv.symm.toAlgHom)
  rw [←AlgHom.comp_assoc,RealAlgebraHomDescent.scalarExtend_comp]

theorem realCoordinateUnitPointEquiv_naturality
    (f : realCoordinates →ₐ[ℝ] B) (g : B →ₐ[ℝ] D) :
    realCoordinateUnitPointEquiv D (g.comp f) =
      Units.map (RealAlgebraHomDescent.scalarExtend g).toMonoidHom
        (realCoordinateUnitPointEquiv B f) := by
  apply Units.ext
  change (realCoordinateHomNativeEquiv D (g.comp f)).val
    (SplitTorus.character ℂ (ℤ × ℤ) (1,0)) =
    RealAlgebraHomDescent.scalarExtend g
      ((realCoordinateHomNativeEquiv B f).val
        (SplitTorus.character ℂ (ℤ × ℤ) (1,0)))
  rw [realCoordinateHomNativeEquiv_naturality]
  rfl

theorem scalarExtensionComm_naturality (g : B →ₐ[ℝ] D)
    (x : RealComplexification.Carrier B) :
    Algebra.TensorProduct.comm ℝ ℂ D (RealAlgebraHomDescent.scalarExtend g x) =
    Algebra.TensorProduct.map g (AlgHom.id ℝ ℂ)
      (Algebra.TensorProduct.comm ℝ ℂ B x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z b => rfl

theorem weilRestrictionPointEquiv_naturality
    (f : realCoordinates →ₐ[ℝ] B) (g : B →ₐ[ℝ] D) :
    weilRestrictionPointEquiv D (g.comp f) =
      Units.map (Algebra.TensorProduct.map g (AlgHom.id ℝ ℂ)).toMonoidHom
        (weilRestrictionPointEquiv B f) := by
  apply Units.ext
  change Algebra.TensorProduct.comm ℝ ℂ D
    (realCoordinateUnitPointEquiv D (g.comp f) : RealComplexification.Carrier D) = _
  rw [realCoordinateUnitPointEquiv_naturality]
  exact scalarExtensionComm_naturality g _

end ComplexDeligneTorus
end CodexAIGC.MixedHodge
