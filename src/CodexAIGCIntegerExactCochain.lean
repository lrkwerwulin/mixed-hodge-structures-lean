import CodexAIGCIntegerQuotientSequence
import Mathlib.Algebra.Homology.Embedding.Extend
noncomputable section
namespace CodexAIGC.MixedHodge.RawIntegerTensorDiagnostic
open CategoryTheory

def integerCochainNat : CochainComplex (ModuleCat ℤ) ℕ :=
  CochainComplex.mk integerSequence.X₁ integerSequence.X₂ integerSequence.X₃
    integerSequence.f integerSequence.g integerSequence.zero
    (fun _ => ⟨ModuleCat.of ℤ PUnit,0,by simp⟩)

/-- The actual integer-indexed three-term cochain complex, extended by zero. -/
def integerCochain : CochainComplex (ModuleCat ℤ) ℤ :=
  integerCochainNat.extend (ComplexShape.embeddingUpIntGE 0)

@[simp] theorem integerCochainNat_X_zero : integerCochainNat.X 0 = ModuleCat.of ℤ ℤ := rfl
@[simp] theorem integerCochainNat_X_one : integerCochainNat.X 1 = ModuleCat.of ℤ ℚ := rfl
@[simp] theorem integerCochainNat_X_two :
    integerCochainNat.X 2 = ModuleCat.of ℤ RationalModuloInteger := rfl

theorem integerCochain_d_squared (i j k : ℤ) :
    integerCochain.d i j ≫ integerCochain.d j k = 0 := integerCochain.d_comp_d i j k
end CodexAIGC.MixedHodge.RawIntegerTensorDiagnostic
