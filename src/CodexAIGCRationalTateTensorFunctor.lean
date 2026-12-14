import CodexAIGCTateComplexLattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Prepared, unverified: the literal rational Tate lattice tensor carrier.
No torsion-free or finite-dimensional term assumption is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.RationalTateTensor
open CategoryTheory
variable (R : Type) [Field R] [Algebra ℚ R] (k : ℤ)

theorem rationalComplexEmbedding_injective : Function.Injective (algebraMap ℚ ℂ) :=
  (algebraMap ℚ ℂ).injective

local instance rationalModule (M : ModuleCat R) : Module ℚ M :=
  Module.compHom M (algebraMap ℚ R)

local instance rationalTower (M : ModuleCat R) : IsScalarTower ℚ R M where
  smul_assoc q r m := by
    rw [Algebra.smul_def q r]
    change (algebraMap ℚ R q * r) • m = (algebraMap ℚ R q) • (r • m)
    exact mul_smul _ _ _

def lineBasis : ℚ ≃ₗ[ℚ] TateComplexLattice.Carrier ℚ k :=
  TateComplexLattice.coefficientEquiv ℚ k rationalComplexEmbedding_injective

def basisEquiv (M : ModuleCat R) :
    (M ⊗[ℚ] TateComplexLattice.Carrier ℚ k) ≃ₗ[R] M :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R M)
    (lineBasis k).symm).trans (TensorProduct.AlgebraTensorModule.rid ℚ R M)

@[simp] theorem basisEquiv_tmul (M : ModuleCat R) (m : M)
    (x : TateComplexLattice.Carrier ℚ k) :
    basisEquiv R k M (m ⊗ₜ[ℚ] x) = (lineBasis k).symm x • m := rfl

def moduleFunctor : ModuleCat R ⥤ ModuleCat R where
  obj M := ModuleCat.of R (M ⊗[ℚ] TateComplexLattice.Carrier ℚ k)
  map f := ModuleCat.ofHom
    (TensorProduct.AlgebraTensorModule.rTensor ℚ (TateComplexLattice.Carrier ℚ k) f.hom)
  map_id M := by
    apply ModuleCat.hom_ext
    exact TensorProduct.AlgebraTensorModule.rTensor_id
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact TensorProduct.AlgebraTensorModule.rTensor_comp g.hom f.hom

instance moduleFunctor_additive : (moduleFunctor R k).Additive where
  map_add := by
    intro M N f g
    apply ModuleCat.hom_ext
    ext m
    simp [moduleFunctor]

theorem basisEquiv_naturality {M N : ModuleCat R} (f : M ⟶ N)
    (x : (moduleFunctor R k).obj M) :
    basisEquiv R k N ((moduleFunctor R k).map f x) = f (basisEquiv R k M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul m a =>
    change (lineBasis k).symm a • f m = f ((lineBasis k).symm a • m)
    exact ((f.hom.restrictScalars ℚ).map_smul _ _).symm

def basisNatIso : moduleFunctor R k ≅ 𝟭 (ModuleCat R) :=
  NatIso.ofComponents (fun M => (basisEquiv R k M).toModuleIso) (by
    intro M N f
    apply ModuleCat.hom_ext
    ext x
    exact basisEquiv_naturality R k f x)

def complex (C : CochainComplex (ModuleCat R) ℤ) : CochainComplex (ModuleCat R) ℤ :=
  ((moduleFunctor R k).mapHomologicalComplex (ComplexShape.up ℤ)).obj C

def basisChainIso (C : CochainComplex (ModuleCat R) ℤ) : complex R k C ≅ C :=
  (NatIso.mapHomologicalComplex (basisNatIso R k) (ComplexShape.up ℤ)).app C

end CodexAIGC.MixedHodge.RationalTateTensor