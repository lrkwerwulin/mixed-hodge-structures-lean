import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct ChangeOfRings
universe u v w
namespace CodexAIGC.MixedHodge.NativeScalarExtension
open CategoryTheory
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- The source-ring action in mathlib's restriction-of-scalars dictionary
is the actual algebra action, proved explicitly. -/
def coefficientIdentity :
    (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S) ≃ₗ[R] S where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    change (@Mul.mul S (inferInstance : Mul S) (algebraMap R S r) x) =
      @SMul.smul R S (inferInstance : SMul R S) r x
    exact (Algebra.smul_def (R:=R) (A:=S) r x).symm

def rawTensorEquiv (M : ModuleCat.{w} R) :
    TensorProduct R ((ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S)) M ≃ₗ[R]
      S ⊗[R] M :=
  TensorProduct.congr coefficientIdentity (LinearEquiv.refl R M)

/-- A genuine dictionary isomorphism from the native ModuleCat scalar
extension to the actual algebra tensor carrier. -/
def tensorEquiv (M : ModuleCat.{w} R) :
    (ModuleCat.extendScalars (algebraMap R S)).obj M ≃ₗ[S] S ⊗[R] M where
  toEquiv := (rawTensorEquiv M).toEquiv
  map_add' := (rawTensorEquiv M).map_add
  map_smul' s x := by
    change (rawTensorEquiv M) (s • x) = s • (rawTensorEquiv M) x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [smul_add,map_add,hx,hy]
    | tmul a m =>
      change (rawTensorEquiv M) ((@Mul.mul S (inferInstance : Mul S) s a) ⊗ₜ[R,algebraMap R S] m) =
        s • (rawTensorEquiv M) (a ⊗ₜ[R] m)
      change (TensorProduct.mk R S M) (@Mul.mul S (inferInstance : Mul S) s a) m =
        s • (TensorProduct.mk R S M a m)
      exact (TensorProduct.smul_tmul' (R:=R) (M:=S) (N:=M) s a m).symm

@[simp] theorem tensorEquiv_tmul (M : ModuleCat.{w} R) (s : S) (m : M) :
    tensorEquiv M (s ⊗ₜ[R,algebraMap R S] m) = s ⊗ₜ[R] m := by
  rfl

@[simp] theorem tensorEquiv_symm_tmul (M : ModuleCat.{w} R) (s : S) (m : M) :
    (tensorEquiv M).symm (s ⊗ₜ[R] m) = s ⊗ₜ[R,algebraMap R S] m := by
  apply (tensorEquiv M).injective
  simp
/-- Actual native-to-tensor scalar extension is natural for every R-linear
map; no filtration compatibility is assumed. -/
theorem tensorEquiv_naturality {M N : ModuleCat.{w} R} (f : M ⟶ N)
    (x : (ModuleCat.extendScalars (algebraMap R S)).obj M) :
    tensorEquiv N ((ModuleCat.extendScalars (algebraMap R S)).map f x) =
      f.hom.baseChange S (tensorEquiv M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a m =>
    simp only [ModuleCat.ExtendScalars.map_tmul,tensorEquiv_tmul,LinearMap.baseChange_tmul]
end CodexAIGC.MixedHodge.NativeScalarExtension