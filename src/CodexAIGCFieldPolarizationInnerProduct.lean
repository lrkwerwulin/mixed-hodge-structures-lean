import CodexAIGCFieldPolarization
import Mathlib.Analysis.InnerProductSpace.TensorProduct
noncomputable section
namespace CodexAIGC.MixedHodge.FieldPolarization
open FieldComplexification
variable {K V : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] {k : ℤ}
/-- The actual polarization Hermitian form gives an inner-product core; only the
convention reverses the two arguments to match mathlib. -/
@[implicit_reducible] def innerCore {H : FieldPureHodgeStructure K V k} (P : FieldPolarization H) :
    InnerProductSpace.Core ℂ (Carrier (K:=K) V) where
  inner x y := fieldWeilHermitian H P.form y x
  conj_inner_symm := by intro x y; exact (P.hermitian_symmetry y x).symm
  re_inner_nonneg := by
    intro x
    change 0 ≤ (fieldWeilHermitian H P.form x x).re
    by_cases hx : x=0
    · subst x; simp [fieldWeilHermitian]
    · exact (P.positive x hx).le
  add_left := by intro x y z; simp [fieldWeilHermitian]
  smul_left := by
    intro x y r
    change P.form.baseChange ℂ (H.weilOperator y) (conj (r • x)) =
      star r * P.form.baseChange ℂ (H.weilOperator y) (conj x)
    rw [conj_smul,map_smul]; rfl
  definite := by
    intro x hx
    by_contra hn
    have hp := P.positive x hn
    change fieldWeilHermitian H P.form x x = 0 at hx
    rw [hx] at hp
    simp at hp
@[simp] theorem innerCore_inner {H : FieldPureHodgeStructure K V k}
    (P : FieldPolarization H) (x y : Carrier (K:=K) V) :
    P.innerCore.inner x y = fieldWeilHermitian H P.form y x := rfl
end CodexAIGC.MixedHodge.FieldPolarization