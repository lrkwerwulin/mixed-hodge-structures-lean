import CodexAIGCFieldSymmetricExteriorPower
import CodexAIGCRealFieldPureBridge
import CodexAIGCRealPureMorphisms

/-! Actual real multilinear constructions in Definition 2.3.
The filtrations come from real tensor powers and the genuine symmetric/exterior
quotient projections. Prepared source; compilation is still required. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge

namespace FieldPureHodgeStructure
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {k : ℤ}

def toRealPure (H : FieldPureHodgeStructure ℝ V k) : RealPureHodgeStructure V k where
  hodge := H.hodge
  opposed := by
    intro p
    rw [← RealFieldPureBridge.conjugate_submodule_eq]
    exact H.opposed p

@[simp] theorem toRealPure_hodge (H : FieldPureHodgeStructure ℝ V k) :
    H.toRealPure.hodge = H.hodge := rfl

@[simp] theorem toRealPure_toFieldPure (H : FieldPureHodgeStructure ℝ V k) :
    H.toRealPure.toFieldPure = H := by
  cases H
  rfl

end FieldPureHodgeStructure

namespace RealPureHodgeStructure
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {k : ℤ}

@[simp] theorem toFieldPure_toRealPure (H : RealPureHodgeStructure V k) :
    H.toFieldPure.toRealPure = H := by
  cases H
  rfl

/-- The actual real n-fold tensor power has weight n*k. -/
def tensorPower (H : RealPureHodgeStructure V k) (n : ℕ) :
    RealPureHodgeStructure (TensorPower ℝ n V) ((n : ℤ)*k) :=
  (H.toFieldPure.tensorPower n).toRealPure

/-- The actual real symmetric power inherits the quotient-image Hodge filtration. -/
def symmetricPower (H : RealPureHodgeStructure V k) (n : ℕ) :
    RealPureHodgeStructure (SymmetricPower ℝ (Fin n) V) ((n : ℤ)*k) :=
  (H.toFieldPure.symmetricPower n).toRealPure

/-- The actual real exterior power inherits the quotient-image Hodge filtration. -/
def exteriorPower (H : RealPureHodgeStructure V k) (n : ℕ) :
    RealPureHodgeStructure (⋀[ℝ]^n V) ((n : ℤ)*k) :=
  (H.toFieldPure.exteriorPower n).toRealPure

@[simp] theorem symmetricPower_hodge_step (H : RealPureHodgeStructure V k) (n : ℕ) (p : ℤ) :
    (H.symmetricPower n).hodge.step p = ((H.tensorPower n).hodge.step p).map
      ((SymmetricPower.mk ℝ (Fin n) V).baseChange ℂ) := rfl

@[simp] theorem exteriorPower_hodge_step (H : RealPureHodgeStructure V k) (n : ℕ) (p : ℤ) :
    (H.exteriorPower n).hodge.step p = ((H.tensorPower n).hodge.step p).map
      ((FieldExteriorPower.mk (K := ℝ) (V := V) n).baseChange ℂ) := rfl

def symmetricPowerProjection (H : RealPureHodgeStructure V k) (n : ℕ) :
    RealPureHodgeMorphism (H.tensorPower n) (H.symmetricPower n) where
  linear := SymmetricPower.mk ℝ (Fin n) V
  preserves := by intro p; exact le_rfl

def exteriorPowerProjection (H : RealPureHodgeStructure V k) (n : ℕ) :
    RealPureHodgeMorphism (H.tensorPower n) (H.exteriorPower n) where
  linear := FieldExteriorPower.mk (K := ℝ) (V := V) n
  preserves := by intro p; exact le_rfl

end RealPureHodgeStructure
end CodexAIGC.MixedHodge
