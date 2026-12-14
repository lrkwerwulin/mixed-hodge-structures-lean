import CodexAIGCGeneralComplexRealDescent

/-! The canonical scalar-extension map of a conjugate-semilinear
involution is a genuine complex-linear equivalence. Its inverse is the
actual real/imaginary fixed-vector expression. -/
noncomputable section
open scoped TensorProduct
universe u
namespace CodexAIGC.MixedHodge.GeneralComplexRealDescent.Data
variable {U : Type u} [AddCommGroup U] [Module ℂ U]

def realPartLinear (D : Data U) : U →ₗ[ℝ] D.fixedSubspace where
  toFun := D.realPart
  map_add' x y := by
    apply Subtype.ext
    change (1/2 : ℂ) • (x+y+D.involution (x+y)) =
      (1/2 : ℂ) • (x+D.involution x) + (1/2 : ℂ) • (y+D.involution y)
    rw [map_add]
    module
  map_smul' r x := by
    apply Subtype.ext
    change (1/2 : ℂ) • ((r : ℂ) • x+D.involution ((r : ℂ) • x)) =
      (r : ℂ) • ((1/2 : ℂ) • (x+D.involution x))
    rw [D.involution.map_smulₛₗ]
    have hr : (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
    rw [hr]
    module

def imaginaryPartLinear (D : Data U) : U →ₗ[ℝ] D.fixedSubspace where
  toFun := D.imaginaryPart
  map_add' x y := by
    apply Subtype.ext
    change (-Complex.I/2 : ℂ) • (x+y-D.involution (x+y)) =
      (-Complex.I/2 : ℂ) • (x-D.involution x) + (-Complex.I/2 : ℂ) • (y-D.involution y)
    rw [map_add]
    module
  map_smul' r x := by
    apply Subtype.ext
    change (-Complex.I/2 : ℂ) • ((r : ℂ) • x-D.involution ((r : ℂ) • x)) =
      (r : ℂ) • ((-Complex.I/2 : ℂ) • (x-D.involution x))
    rw [D.involution.map_smulₛₗ]
    have hr : (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
    rw [hr]
    module

theorem realPart_complexificationMap (D : Data U) (x : ℂ ⊗[ℝ] D.fixedSubspace) :
    D.realPart (D.complexificationMap x) = RealComplexification.realProjection x := by
  change D.realPartLinear (D.complexificationMap x) = RealComplexification.realProjection x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z a => exact D.realPart_smul_fixed z a

theorem imaginaryPart_complexificationMap (D : Data U) (x : ℂ ⊗[ℝ] D.fixedSubspace) :
    D.imaginaryPart (D.complexificationMap x) = RealComplexification.imaginaryProjection x := by
  change D.imaginaryPartLinear (D.complexificationMap x) = RealComplexification.imaginaryProjection x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z a => exact D.imaginaryPart_smul_fixed z a

theorem complexificationMap_injective (D : Data U) : Function.Injective D.complexificationMap := by
  intro x y h
  have hre : RealComplexification.realProjection x = RealComplexification.realProjection y :=
    (D.realPart_complexificationMap x).symm.trans ((congrArg D.realPart h).trans (D.realPart_complexificationMap y))
  have him : RealComplexification.imaginaryProjection x = RealComplexification.imaginaryProjection y :=
    (D.imaginaryPart_complexificationMap x).symm.trans ((congrArg D.imaginaryPart h).trans (D.imaginaryPart_complexificationMap y))
  rw [← RealComplexification.real_imaginary_reconstruction x,
    ← RealComplexification.real_imaginary_reconstruction y, hre, him]

theorem complexificationMap_surjective (D : Data U) : Function.Surjective D.complexificationMap :=
  fun x => ⟨D.inverseCandidate x,D.complexificationMap_inverseCandidate x⟩

/-- Effective actual real descent in arbitrary dimension. -/
def complexificationEquiv (D : Data U) : ℂ ⊗[ℝ] D.fixedSubspace ≃ₗ[ℂ] U :=
  LinearEquiv.ofBijective D.complexificationMap
    ⟨D.complexificationMap_injective,D.complexificationMap_surjective⟩

@[simp] theorem complexificationEquiv_tmul (D : Data U) (z : ℂ) (a : D.fixedSubspace) :
    D.complexificationEquiv (z ⊗ₜ[ℝ] a) = z • (a : U) := rfl

theorem complexificationEquiv_symm (D : Data U) (x : U) :
    D.complexificationEquiv.symm x =
      (1 : ℂ) ⊗ₜ[ℝ] D.realPart x + Complex.I ⊗ₜ[ℝ] D.imaginaryPart x := by
  apply D.complexificationEquiv.injective
  exact (D.complexificationEquiv.apply_symm_apply x).trans
    (D.complexificationMap_inverseCandidate x).symm

end CodexAIGC.MixedHodge.GeneralComplexRealDescent.Data