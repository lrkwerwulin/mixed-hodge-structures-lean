import CodexAIGCFieldPolarizationConstruction
import CodexAIGCFieldPolarizationTensorOrthogonality
import CodexAIGCFieldPolarizationTensorHermitian
noncomputable section
namespace CodexAIGC.MixedHodge.FieldPolarization
variable {K V U : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U] {k l : ℤ}
  {H : FieldPureHodgeStructure K V k} {G : FieldPureHodgeStructure K U l}
/-- The genuine tensor product polarization has the source bilinear product,
with its parity, exact orthogonality and positivity all derived. -/
def tensor (P : FieldPolarization H) (Q : FieldPolarization G) : FieldPolarization (H.tensor G) :=
  ofPositiveOrthogonal (H.tensor G) (tensorForm P.form Q.form)
    (tensorForm_parity P.form Q.form k l P.parity_symmetry Q.parity_symmetry)
    (tensorForm_hodge_orthogonal_le P Q) (tensorHermitian_positive P Q)
@[simp] theorem tensor_form (P : FieldPolarization H) (Q : FieldPolarization G) :
    (P.tensor Q).form = tensorForm P.form Q.form := rfl
end CodexAIGC.MixedHodge.FieldPolarization