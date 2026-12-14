import CodexAIGCSplitTorusCoefficientCoassociativity
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.Finite

/-! The actual internal character decomposition is derived from the
coaction laws. No diagonalizability, finite weights, or projections are
assumptions on the representation. -/
noncomputable section
open scoped TensorProduct DirectSum
universe u v w
namespace CodexAIGC.MixedHodge.SplitTorus.Comodule
variable {K : Type u} [Field K] {I : Type v} [AddCommGroup I]
  {V : Type w} [AddCommGroup V] [Module K V]

omit [AddCommGroup I] in
theorem weightSpaces_independent (D : Comodule K I V) : iSupIndep D.weightSpace := by
  classical
  intro i
  apply Submodule.disjoint_def.mpr
  intro x hxi hxr
  have hk : (⨆ (j) (_ : j ≠ i), D.weightSpace j) ≤ LinearMap.ker (D.projection i) := by
    apply iSup_le
    intro j
    apply iSup_le
    intro hji y hy
    change D.projection i y = 0
    simpa only [if_neg (Ne.symm hji)] using D.projection_on_weight i j y hy
  have hz : D.projection i x = 0 := hk hxr
  have hi : D.projection i x = x := by
    simpa using D.projection_on_weight i i x hxi
  exact hi.symm.trans hz

omit [AddCommGroup I] in
theorem weightSpaces_span (D : Comodule K I V) : (⨆ i, D.weightSpace i) = ⊤ := by
  classical
  apply Submodule.eq_top_iff'.mpr
  intro x
  have hs := D.sum_projection x
  change (D.coefficients x).sum (fun _ y => y) = x at hs
  rw [← hs, Finsupp.sum]
  apply Submodule.sum_mem
  intro i _
  apply le_iSup D.weightSpace i
  exact D.projection_mem i x

variable [DecidableEq I]

omit [AddCommGroup I] in
theorem weightSpaces_internal (D : Comodule K I V) :
    DirectSum.IsInternal D.weightSpace := by
  classical
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    D.weightSpaces_independent D.weightSpaces_span

omit [DecidableEq I] [AddCommGroup I] in
theorem finite_weight_support [Module.Finite K V] (D : Comodule K I V) :
    {i : I | D.weightSpace i ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep D.weightSpaces_independent

end CodexAIGC.MixedHodge.SplitTorus.Comodule
