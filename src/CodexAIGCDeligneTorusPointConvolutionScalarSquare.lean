import CodexAIGCDeligneTorusWeilPointNaturality
import CodexAIGCDeligneTorusRealHopfAlgebra
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! Actual Hopf convolution commutes with the canonical scalar extension
of fixed-coordinate algebra homomorphisms into arbitrary real algebras. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
universe u
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus
variable {B : Type u} [CommRing B] [Algebra ℝ B]

def nativePointHom (f : realCoordinates →ₐ[ℝ] B) :
    CoordinateAlgebra →ₐ[ℂ] RealComplexification.Carrier B :=
  (realCoordinateHomNativeEquiv B f).val

theorem nativePointHom_real (f : realCoordinates →ₐ[ℝ] B) (a : realCoordinates) :
    nativePointHom f (a : CoordinateAlgebra) = RealComplexification.realEmbedding B (f a) := by
  have h : realCoordinatesComplexificationEquiv (1 ⊗ₜ[ℝ] a) = (a : CoordinateAlgebra) := by
    rw [realCoordinatesComplexificationEquiv_tmul,one_smul]
  change RealAlgebraHomDescent.scalarExtend f
    (realCoordinatesComplexificationEquiv.symm (a : CoordinateAlgebra)) = _
  rw [←h,AlgEquiv.symm_apply_apply,RealAlgebraHomDescent.scalarExtend_tmul]
  rfl

theorem pointTensorEvaluation_scalar_square
    (f g : realCoordinates →ₐ[ℝ] B) (t : realCoordinates ⊗[ℝ] realCoordinates) :
    RealComplexification.realEmbedding B
      (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _) t) =
    Algebra.TensorProduct.lift (nativePointHom f) (nativePointHom g)
      (fun _ _ => Commute.all _ _) (realCoordinateTensorEmbedding t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a b =>
    rw [realCoordinateTensorEmbedding_tmul,Algebra.TensorProduct.lift_tmul,
      Algebra.TensorProduct.lift_tmul,nativePointHom_real,nativePointHom_real]
    change (Algebra.TensorProduct.includeRight : B →ₐ[ℝ] RealComplexification.Carrier B)
      (f a * g b) = _
    exact map_mul (Algebra.TensorProduct.includeRight : B →ₐ[ℝ] RealComplexification.Carrier B) _ _

def realPointConvolution (f g : realCoordinates →ₐ[ℝ] B) : realCoordinates →ₐ[ℝ] B :=
  (WithConv.toConv f * WithConv.toConv g).ofConv

def nativePointConvolution (f g : realCoordinates →ₐ[ℝ] B) :
    CoordinateAlgebra →ₐ[ℂ] RealComplexification.Carrier B :=
  (WithConv.toConv (nativePointHom f) * WithConv.toConv (nativePointHom g)).ofConv

theorem nativePointConvolution_real (f g : realCoordinates →ₐ[ℝ] B) (a : realCoordinates) :
    nativePointConvolution f g (a : CoordinateAlgebra) =
      RealComplexification.realEmbedding B (realPointConvolution f g a) := by
  change (WithConv.toConv (nativePointHom f) * WithConv.toConv (nativePointHom g))
      (a : CoordinateAlgebra) =
    RealComplexification.realEmbedding B ((WithConv.toConv f * WithConv.toConv g) a)
  rw [AlgHom.convMul_apply,AlgHom.convMul_apply]
  change Algebra.TensorProduct.lift (nativePointHom f) (nativePointHom g)
    (fun _ _ => Commute.all _ _) (Coalgebra.comul (R := ℂ) (a : CoordinateAlgebra)) = _
  rw [←realCoordinateTensorEmbedding_comul]
  exact (pointTensorEvaluation_scalar_square f g (realCoordinateComul a)).symm

theorem nativePointHom_convolution (f g : realCoordinates →ₐ[ℝ] B) :
    nativePointHom (realPointConvolution f g) = nativePointConvolution f g := by
  apply AlgHom.ext
  intro a
  obtain ⟨x,rfl⟩ := realCoordinatesComplexificationEquiv.surjective a
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z a =>
    rw [realCoordinatesComplexificationEquiv_tmul]
    change (nativePointHom (realPointConvolution f g)).toLinearMap (z • (a : CoordinateAlgebra)) =
      (nativePointConvolution f g).toLinearMap (z • (a : CoordinateAlgebra))
    rw [
      (nativePointHom (realPointConvolution f g)).toLinearMap.map_smul,
      (nativePointConvolution f g).toLinearMap.map_smul]
    change z • nativePointHom (realPointConvolution f g) (a : CoordinateAlgebra) =
      z • nativePointConvolution f g (a : CoordinateAlgebra)
    rw [nativePointHom_real,nativePointConvolution_real]

end CodexAIGC.MixedHodge.ComplexDeligneTorus
