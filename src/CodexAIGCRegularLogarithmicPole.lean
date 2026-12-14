import CodexAIGCPetersSteenbrinkCh04Sec01Statements

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.RegularLogarithmicPole
open MixedHodge.PetersSteenbrink.Ch04

theorem equation_analytic {X : AnalyticManifold} {N : ℕ}
    {D : Fin N → Set X.space} {x : X.space} (c : AdaptedChart D x)
    (z : Coordinates X) : AnalyticAt ℂ (localEquation c) z := by
  exact Finset.analyticAt_fun_prod Finset.univ (fun i _ =>
    (ContinuousLinearMap.proj (Fin.castLE c.branches_le i) : Coordinates X →L[ℂ] ℂ).analyticAt z)

theorem pole {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Set X.space) (p : ℕ) (a : HolomorphicForm X V p) :
    HasSimplePole D V p (formRestrict X Set.inter_subset_left p a) := by
  intro x hx
  let c := Classical.choice (D.adapted x)
  let b := formRestrict X (show V ∩ c.chart.val.source ⊆ V from Set.inter_subset_left) p a
  let bq := HolomorphicLocalScalarProduct.form c.chart Set.inter_subset_right
    (localEquation c) (fun y _ => equation_analytic c (c.chart.val y)) b
  refine ⟨c,bq,?_⟩
  intro z hz
  have hzB : z ∈ chartDomain X (V ∩ c.chart.val.source) c.chart :=
    ⟨hz.1,interior_mono Set.inter_subset_left hz.2⟩
  have hzA : z ∈ chartDomain X (V ∩ D.openComplement) c.chart :=
    ⟨hz.1,interior_mono (show V ∩ c.chart.val.source ∩ D.openComplement ⊆
      V ∩ D.openComplement from fun y hy => ⟨hy.1.1,hy.2⟩) hz.2⟩
  rw [HolomorphicLocalScalarProduct.formula _ _ _ _ _ _ _ hzB]
  change localEquation c (c.chart.val (c.chart.val.symm z)) •
      (if z ∈ chartDomain X (V ∩ c.chart.val.source) c.chart then a.val c.chart z else 0) =
    localEquation c z •
      (if z ∈ chartDomain X (V ∩ D.openComplement) c.chart then a.val c.chart z else 0)
  rw [c.chart.val.right_inv hz.1,if_pos hzB,if_pos hzA]

theorem logarithmic {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Set X.space) (p : ℕ) (a : HolomorphicForm X V p) :
    formRestrict X Set.inter_subset_left p a ∈ logarithmicFormSubmodule D V p := by
  refine ⟨pole D V p a,?_⟩
  have he := LinearMap.congr_fun (formDerivative_restrict X
    (show V ∩ D.openComplement ⊆ V from Set.inter_subset_left) p) a
  change formDerivative X (V ∩ D.openComplement) p
    (formRestrict X Set.inter_subset_left p a) =
    formRestrict X Set.inter_subset_left (p+1) (formDerivative X V p a) at he
  rw [he]
  exact pole D V (p+1) (formDerivative X V p a)

end CodexAIGC.RegularLogarithmicPole
