import CodexAIGCSl2HomogeneousPolynomialBasis
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.Module

/-! Genuine SL(2,R) actions on the actual homogeneous polynomial spaces.
The variable swap matches the ordered matrix basis used by the book. This
file constructs a group representation; its derivative is a separate proof. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
open MvPolynomial

def matrixSubstitution (A : Matrix (Fin 2) (Fin 2) ℝ) : Polynomial →ₐ[ℝ] Polynomial :=
  MvPolynomial.aeval (fun i => ∑ j : Fin 2, A i j • X j)

@[simp] theorem matrixSubstitution_X (A : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    matrixSubstitution A (X i) = ∑ j : Fin 2, A i j • X j :=
  MvPolynomial.aeval_X _ _

theorem matrixSubstitution_comp (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (matrixSubstitution A).comp (matrixSubstitution B) = matrixSubstitution (B*A) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;>
    simp [AlgHom.comp_apply, Fin.sum_univ_two, Matrix.mul_apply,
      map_add, map_smul, add_smul, smul_add, smul_smul] <;> module

@[simp] theorem matrixSubstitution_one :
    matrixSubstitution (1 : Matrix (Fin 2) (Fin 2) ℝ) = AlgHom.id ℝ Polynomial := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [Matrix.one_apply]

theorem matrixSubstitution_homogeneous (A : Matrix (Fin 2) (Fin 2) ℝ)
    {m : ℕ} {p : Polynomial} (hp : p ∈ Homogeneous m) :
    matrixSubstitution A p ∈ Homogeneous m := by
  change MvPolynomial.IsHomogeneous p m at hp
  change MvPolynomial.IsHomogeneous (matrixSubstitution A p) m
  simpa only [matrixSubstitution, Nat.one_mul] using hp.aeval (n := 1)
    (fun i => ∑ j : Fin 2, A i j • X j) (fun i => by
      apply (MvPolynomial.homogeneousSubmodule (Fin 2) ℝ 1).sum_mem
      intro j _
      exact (MvPolynomial.homogeneousSubmodule (Fin 2) ℝ 1).smul_mem
        (A i j) (MvPolynomial.isHomogeneous_X ℝ j))

abbrev RealSl2Group := Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- S*g^(-1)*S, implemented by the actual index-permutation algebra equivalence. -/
def inverseSwapMatrix (g : RealSl2Group) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.reindexAlgEquiv ℝ ℝ (Equiv.swap (0 : Fin 2) 1)
    ((g⁻¹ : RealSl2Group) : Matrix (Fin 2) (Fin 2) ℝ)

@[simp] theorem inverseSwapMatrix_one :
    inverseSwapMatrix 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  simp [inverseSwapMatrix, Matrix.SpecialLinearGroup.coe_one]

theorem inverseSwapMatrix_mul (g h : RealSl2Group) :
    inverseSwapMatrix (g*h) = inverseSwapMatrix h * inverseSwapMatrix g := by
  simp [inverseSwapMatrix, mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul]

def polynomialGroupRepresentation : RealSl2Group →* (Polynomial →ₐ[ℝ] Polynomial) where
  toFun g := matrixSubstitution (inverseSwapMatrix g)
  map_one' := by
    change matrixSubstitution (inverseSwapMatrix 1) = AlgHom.id ℝ Polynomial
    rw [inverseSwapMatrix_one, matrixSubstitution_one]
  map_mul' g h := by
    change matrixSubstitution (inverseSwapMatrix (g*h)) =
      (matrixSubstitution (inverseSwapMatrix g)).comp
        (matrixSubstitution (inverseSwapMatrix h))
    rw [matrixSubstitution_comp, inverseSwapMatrix_mul]

def homogeneousGroupOperator (m : ℕ) (g : RealSl2Group) : Module.End ℝ (Homogeneous m) where
  toFun p := ⟨polynomialGroupRepresentation g (p : Polynomial),
    matrixSubstitution_homogeneous _ p.property⟩
  map_add' p q := by
    apply Subtype.ext
    exact map_add (polynomialGroupRepresentation g) (p : Polynomial) (q : Polynomial)
  map_smul' r p := by
    apply Subtype.ext
    exact map_smul (polynomialGroupRepresentation g) r (p : Polynomial)

def homogeneousGroupRepresentation (m : ℕ) : RealSl2Group →* Module.End ℝ (Homogeneous m) where
  toFun := homogeneousGroupOperator m
  map_one' := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    exact congrArg (fun f : Polynomial →ₐ[ℝ] Polynomial => f (p : Polynomial))
      polynomialGroupRepresentation.map_one
  map_mul' g h := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    exact congrArg (fun f : Polynomial →ₐ[ℝ] Polynomial => f (p : Polynomial))
      (polynomialGroupRepresentation.map_mul g h)

@[simp] theorem homogeneousGroupRepresentation_apply (m : ℕ) (g : RealSl2Group)
    (p : Homogeneous m) :
    (homogeneousGroupRepresentation m g p : Polynomial) =
      matrixSubstitution (inverseSwapMatrix g) (p : Polynomial) := rfl

end CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
