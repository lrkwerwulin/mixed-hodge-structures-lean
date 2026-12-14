import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.CategoryTheory.Functor.Category

/-! Actual: a genuine finite free module represents its tensor
functor by finitely many copies. The basis coordinates are natural in the
module and thus in every presheaf. No derived comparison is assumed. -/
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.FiniteFreeTensorRepresentation
open CategoryTheory
variable {R : Type} [CommRing R] {S : Type} [AddCommGroup S] [Module R S]
  {ι : Type} [Fintype ι] (b : Module.Basis ι R S)

local instance : DecidableEq ι := Classical.decEq ι

def coordinateEquiv (M : ModuleCat R) : S ⊗[R] M ≃ₗ[R] (ι → M) :=
  TensorProduct.equivFinsuppOfBasisLeft b ≪≫ₗ Finsupp.linearEquivFunOnFinite R M ι

@[simp]
lemma coordinateEquiv_tmul (M : ModuleCat R) (s : S) (m : M) (i : ι) :
    coordinateEquiv b M (s ⊗ₜ[R] m) i = b.repr s i • m := by
  simp [coordinateEquiv]

@[simp]
lemma coordinateEquiv_basis_tmul (M : ModuleCat R) (j : ι) (m : M) :
    coordinateEquiv b M (b j ⊗ₜ[R] m) = Pi.single j m := by
  classical
  ext i
  by_cases h : i = j
  · subst i; simp [coordinateEquiv_tmul]
  · simp [coordinateEquiv_tmul, h]

lemma coordinateEquiv_naturality {M N : ModuleCat R} (g : M ⟶ N)
    (z : S ⊗[R] M) :
    coordinateEquiv b N ((g.hom.lTensor S) z) =
      fun i => g (coordinateEquiv b M z i) := by
  induction z using TensorProduct.induction_on with
  | zero => ext i; simp
  | tmul s m => ext i; simp [coordinateEquiv_tmul]
  | add x y hx hy => ext i; simp [map_add, hx, hy]

def tensorFunctor : ModuleCat R ⥤ ModuleCat R where
  obj M := ModuleCat.of R (S ⊗[R] M)
  map g := ModuleCat.ofHom (g.hom.lTensor S)
  map_id M := by ext s m; rfl
  map_comp g h := by ext s m; rfl

def powerFunctor : ModuleCat R ⥤ ModuleCat R where
  obj M := ModuleCat.of R (ι → M)
  map g := ModuleCat.ofHom
    { toFun x := fun i => g (x i)
      map_add' x y := by ext i; exact map_add g.hom _ _
      map_smul' r x := by ext i; exact map_smul g.hom r _ }
  map_id M := by ext x i; rfl
  map_comp g h := by ext x i; rfl

def tensorPowerNatIso : tensorFunctor (R := R) (S := S) ≅ powerFunctor (R := R) (ι := ι) :=
  NatIso.ofComponents (fun M => (coordinateEquiv b M).toModuleIso)
    (by intro M N g; ext z; exact coordinateEquiv_naturality b g z)

def presheafTensorPowerIso {C : Type*} [Category* C] (P : C ⥤ ModuleCat R) :
    P ⋙ tensorFunctor (R := R) (S := S) ≅ P ⋙ powerFunctor (R := R) (ι := ι) :=
  Functor.isoWhiskerLeft P (tensorPowerNatIso b)

end CodexAIGC.MixedHodge.FiniteFreeTensorRepresentation





