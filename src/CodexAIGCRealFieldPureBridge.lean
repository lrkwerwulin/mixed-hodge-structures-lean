import CodexAIGCFieldPureHodge
import CodexAIGCRealPureHodge
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
namespace RealFieldPureBridge
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem conjugation_eq (x : ℂ ⊗[ℝ] V) :
    FieldComplexification.conj (K:=ℝ) x = RealComplexification.conj x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul z v => simp only [FieldComplexification.conj_tmul, RealComplexification.conj_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem conjugate_submodule_eq (P : Submodule ℂ (ℂ ⊗[ℝ] V)) :
    FieldComplexification.conjSubmodule (K:=ℝ) P = RealComplexification.conjSubmodule P := by
  ext x
  simp only [FieldComplexification.mem_conjSubmodule, RealComplexification.mem_conjSubmodule,
    conjugation_eq]
end RealFieldPureBridge
namespace RealPureHodgeStructure
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {k : ℤ}

/-- A real pure structure is a field-coefficient pure structure for the actual
field ℝ, with identical complexified carrier and filtration. -/
def toFieldPure (H : RealPureHodgeStructure V k) : FieldPureHodgeStructure ℝ V k where
  hodge := H.hodge
  opposed := by
    intro p
    rw [RealFieldPureBridge.conjugate_submodule_eq]
    exact H.opposed p

@[simp] theorem toFieldPure_hodge (H : RealPureHodgeStructure V k) :
    H.toFieldPure.hodge = H.hodge := rfl

@[simp] theorem toFieldPure_component (H : RealPureHodgeStructure V k) (p q : ℤ) :
    H.toFieldPure.component p q = H.component p q := by
  simp only [FieldPureHodgeStructure.component, RealPureHodgeStructure.component,
    toFieldPure_hodge, RealFieldPureBridge.conjugate_submodule_eq]
end RealPureHodgeStructure
end CodexAIGC.MixedHodge