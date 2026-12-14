import CodexAIGCPetersSteenbrinkCh04Sec01Statements
import CodexAIGCLinearAnalyticChart
import CodexAIGCFiniteBranchPermutation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace
namespace CodexAIGC.PermutedAdaptedChart
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} {N : ℕ} {D : Fin N → Set X.space} {x : X.space}
  (c : AdaptedChart D x) (s : Equiv.Perm (Fin c.branches))

def chart : AdaptedChart D x where
  chart := LinearAnalyticChart.chart c.chart
    (LinearAnalyticChart.permutation (FiniteBranchPermutation.ambient c.branches_le s))
  contains := c.contains
  branches := c.branches
  branches_le := c.branches_le
  label := s.toEmbedding.trans c.label
  component_equation := by
    intro j y hy
    change y ∈ c.chart.val.source at hy
    change y ∈ D j ↔ ∃ a : Fin c.branches, c.label (s a) = j ∧
      c.chart.val y (FiniteBranchPermutation.ambient c.branches_le s
        (Fin.castLE c.branches_le a)) = 0
    simp only [FiniteBranchPermutation.ambient_apply]
    rw [c.component_equation j y hy]
    constructor
    · rintro ⟨a,ha,hz⟩
      exact ⟨s.symm a,by simpa only [s.apply_symm_apply] using ha,
        by simpa only [s.apply_symm_apply] using hz⟩
    · rintro ⟨a,ha,hz⟩
      exact ⟨s a,ha,hz⟩

theorem source : (chart c s).chart.val.source = c.chart.val.source := rfl

theorem label_apply (a : Fin c.branches) : (chart c s).label a = c.label (s a) := rfl

theorem coordinate (y : X.space) (a : Fin c.branches) :
    (chart c s).chart.val y (Fin.castLE (chart c s).branches_le a) =
      c.chart.val y (Fin.castLE c.branches_le (s a)) := by
  change c.chart.val y (FiniteBranchPermutation.ambient c.branches_le s
    (Fin.castLE c.branches_le a)) = _
  rw [FiniteBranchPermutation.ambient_apply]

end CodexAIGC.PermutedAdaptedChart
