import CodexAIGCPetersSteenbrinkCh04HolomorphicFunctions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open TopologicalSpace
namespace CodexAIGC.HolomorphicScalarTower
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

theorem scalarTower (X : AnalyticManifold) (V : Opens X.space) (p : ℕ) :
    letI : SMul (HolomorphicFunction X V) (HolomorphicForm X V p) :=
      ⟨coefficientFormMultiply X V p⟩
    IsScalarTower ℂ (HolomorphicFunction X V) (HolomorphicForm X V p) := by
  letI : SMul (HolomorphicFunction X V) (HolomorphicForm X V p) :=
    ⟨coefficientFormMultiply X V p⟩
  refine { smul_assoc := ?_ }
  intro c f a
  apply Subtype.ext
  funext e z
  change (coefficientFormMultiply X V p (c • f) a).val e z =
    c • (coefficientFormMultiply X V p f a).val e z
  by_cases hz : z ∈ chartDomain X V e
  · simp only [coefficientFormMultiply,dif_pos hz]
    change (c * f.val ⟨e.val.symm z,interior_subset hz.2⟩) • a.val e z =
      c • (f.val ⟨e.val.symm z,interior_subset hz.2⟩ • a.val e z)
    exact mul_smul c _ _
  · simp only [coefficientFormMultiply,dif_neg hz]
    ext v
    change (0 : ℂ) = c * 0
    exact (mul_zero c).symm

end CodexAIGC.HolomorphicScalarTower
