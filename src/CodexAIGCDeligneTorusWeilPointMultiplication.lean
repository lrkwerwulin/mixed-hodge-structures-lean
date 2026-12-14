import CodexAIGCDeligneTorusPointConvolutionScalarSquare

/-! The natural Weil restriction point equivalence preserves the actual
Hopf convolution multiplication, not a multiplication supplied by
transport along the point-set equivalence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
universe u
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus
variable (B : Type u) [CommRing B] [Algebra ℝ B]

theorem realCoordinateUnitPointEquiv_convolution
    (f g : realCoordinates →ₐ[ℝ] B) :
    realCoordinateUnitPointEquiv B (realPointConvolution f g) =
      realCoordinateUnitPointEquiv B f * realCoordinateUnitPointEquiv B g := by
  apply Units.ext
  change nativePointHom (realPointConvolution f g)
      (SplitTorus.character ℂ (ℤ × ℤ) (1,0)) =
    nativePointHom f (SplitTorus.character ℂ (ℤ × ℤ) (1,0)) *
      nativePointHom g (SplitTorus.character ℂ (ℤ × ℤ) (1,0))
  rw [nativePointHom_convolution]
  change (WithConv.toConv (nativePointHom f) * WithConv.toConv (nativePointHom g))
    (SplitTorus.character ℂ (ℤ × ℤ) (1,0)) = _
  rw [AlgHom.convMul_apply,SplitTorus.character_comul,Algebra.TensorProduct.lift_tmul]

def nativeWeilRestrictionPointMulEquiv :
    WithConv (realCoordinates →ₐ[ℝ] B) ≃* (RealComplexification.Carrier B)ˣ where
  __ := (WithConv.equiv (realCoordinates →ₐ[ℝ] B)).trans (realCoordinateUnitPointEquiv B)
  map_mul' f g := realCoordinateUnitPointEquiv_convolution B f.ofConv g.ofConv

def weilRestrictionPointMulEquiv :
    WithConv (realCoordinates →ₐ[ℝ] B) ≃* (B ⊗[ℝ] ℂ)ˣ :=
  (nativeWeilRestrictionPointMulEquiv B).trans (scalarExtensionUnitCommEquiv B)

theorem weilRestrictionPointMulEquiv_naturality
    {D : Type*} [CommRing D] [Algebra ℝ D]
    (f : WithConv (realCoordinates →ₐ[ℝ] B)) (g : B →ₐ[ℝ] D) :
    weilRestrictionPointMulEquiv D (WithConv.toConv (g.comp f.ofConv)) =
      Units.map (Algebra.TensorProduct.map g (AlgHom.id ℝ ℂ)).toMonoidHom
        (weilRestrictionPointMulEquiv B f) :=
  weilRestrictionPointEquiv_naturality f.ofConv g

end CodexAIGC.MixedHodge.ComplexDeligneTorus
