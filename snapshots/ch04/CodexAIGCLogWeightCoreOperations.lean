import CodexAIGCCh04Sec01StatementsCore

/-! The original weight-expression operations exposed for the concentration proof. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex Filter
open scoped TensorProduct Topology
attribute [local instance] Classical.propDecidable

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients

namespace CodexLocalLogExpressionDifferential
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X} {x : X.space}
    {c : AdaptedChart D.component x} {V : Set X.space}

private theorem coordinate_ne (z : Coordinates X)
    (hz : z ∈ chartDomain X (V ∩ D.openComplement) c.chart) (i : Fin c.branches) :
    z (Fin.castLE c.branches_le i) ≠ 0 := by
  intro hi
  have hy : c.chart.val.symm z ∈ D.component (c.label i) :=
    (c.component_equation (c.label i) _ (c.chart.val.map_target hz.1)).2
      ⟨i,rfl,by simpa only [c.chart.val.right_inv hz.1] using hi⟩
  exact (interior_subset hz.2).2 (Set.mem_iUnion.2 ⟨c.label i,hy⟩)

private theorem dlog_analytic (i : Fin X.dimension) (z : Coordinates X) (hi : z i ≠ 0) :
    AnalyticAt ℂ (dlogCoordinate X i) z := by
  let l : Coordinates X →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have h : AnalyticAt ℂ (fun w : Coordinates X => (w i)⁻¹) z :=
    (l.analyticAt z).inv hi
  have h' := h.smul (show AnalyticAt ℂ (fun _ : Coordinates X => RightWedgeAlternatize.one l) z from analyticAt_const)
  convert h' using 1
  funext w
  ext v
  rfl

theorem analytic {p m : ℕ} (a : LocalLogExpression c V p m) (z : Coordinates X)
    (hz : z ∈ chartDomain X (V ∩ D.openComplement) c.chart) : AnalyticAt ℂ a.evaluate z := by
  induction a with
  | ordinary p a =>
    exact a.property.2 c.chart z ⟨hz.1,interior_mono Set.inter_subset_left hz.2⟩
  | add a b ha hb => exact ha.add hb
  | scale r a ha =>
    change AnalyticAt ℂ (r • a.evaluate) z
    exact ha.const_smul (c := r)
  | increase a ha => exact ha
  | logFactor i a ha =>
    have hd := dlog_analytic (Fin.castLE c.branches_le i) z (coordinate_ne z hz i)
    simpa only [LocalLogExpression.evaluate,HolomorphicChartOperations.wedge_eq] using
      (ComplexAlternatingWedge.analyticAt _ _ (a.evaluate z,dlogCoordinate X (Fin.castLE c.branches_le i) z)).comp₂ ha hd

def derivative : ∀ {p m}, LocalLogExpression c V p m → LocalLogExpression c V (p+1) m
  | _,_,.ordinary p a => .ordinary (p+1) (formDerivative X V p a)
  | _,_,.add a b => .add (derivative a) (derivative b)
  | _,_,.scale r a => .scale r (derivative a)
  | _,_,.logFactor i a => .logFactor i (derivative a)
  | _,_,.increase a => .increase (derivative a)

theorem derivative_evaluate {p m : ℕ} (a : LocalLogExpression c V p m) (z : Coordinates X)
    (hz : z ∈ chartDomain X (V ∩ D.openComplement) c.chart) :
    (derivative a).evaluate z = extDeriv a.evaluate z := by
  induction a with
  | ordinary p a =>
    change (if z ∈ chartDomain X V c.chart then extDeriv (a.val c.chart) z else 0) = _
    exact if_pos ⟨hz.1,interior_mono Set.inter_subset_left hz.2⟩
  | add a b ha hb =>
    change (derivative a).evaluate z + (derivative b).evaluate z = _
    rw [ha,hb]
    exact (extDeriv_fun_add (analytic a z hz).differentiableAt (analytic b z hz).differentiableAt).symm
  | scale r a ha =>
    change r • (derivative a).evaluate z = _
    rw [ha]
    change r • extDeriv a.evaluate z = extDeriv (r • a.evaluate) z
    exact (extDeriv_smul r a.evaluate).symm
  | increase a ha => exact ha
  | logFactor i a ha =>
    let l : Coordinates X →L[ℂ] ℂ := ContinuousLinearMap.proj (Fin.castLE c.branches_le i)
    have he (w : Coordinates X) : dlogCoordinate X (Fin.castLE c.branches_le i) w =
        (l w)⁻¹ • RightWedgeAlternatize.one l := by ext v; rfl
    have hd := ScalarWedgeDifferential.right_inverse l a.evaluate z
      (analytic a z hz).differentiableAt (coordinate_ne z hz i)
    change localWedge X ((derivative a).evaluate z) (dlogCoordinate X (Fin.castLE c.branches_le i) z) = _
    rw [ha]
    simpa only [LocalLogExpression.evaluate,HolomorphicChartOperations.wedge_eq,he] using hd.symm

end CodexLocalLogExpressionDifferential

namespace CodexLogWeightDifferentialClosure
open MixedHodge.PetersSteenbrink.Ch04 CodexLocalLogExpressionDifferential
variable {X : AnalyticManifold}

theorem membership (D : SimpleNormalCrossingDivisor X) (V : Set X.space) (p : ℕ) (m : ℤ)
    {a : LogarithmicForm D V p} (ha : LogWeightMembership D V p m a) :
    LogWeightMembership D V (p+1) m (logFormDerivative D V p a) := by
  rw [LogWeightMembership] at ha ⊢
  split_ifs at ha ⊢ with hm
  · rw [ha,map_zero]
  intro x hx
  obtain ⟨c,O,hxO,hc,e,he⟩ := ha x hx
  refine ⟨c,O,hxO,hc,derivative e,?_⟩
  intro z hz
  have hzV : z ∈ chartDomain X (V ∩ D.openComplement) c.chart :=
    ⟨hz.1,interior_mono (show (V ∩ (O : Set X.space)) ∩ D.openComplement ⊆
      V ∩ D.openComplement from fun y hy => ⟨hy.1.1,hy.2⟩) hz.2⟩
  have heq : a.val.val c.chart =ᶠ[nhds z] e.evaluate := by
    filter_upwards [(c.chart.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz] with w hw
    exact he w hw
  rw [derivative_evaluate e z hz]
  change (if z ∈ chartDomain X (V ∩ D.openComplement) c.chart then
    extDeriv (a.val.val c.chart) z else 0) = _
  rw [if_pos hzV]
  exact heq.extDeriv_eq

end CodexLogWeightDifferentialClosure

namespace CodexLogWeightOrderProof
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
variable {X : AnalyticManifold}

private def raise {N : ℕ} {D : Fin N → Set X.space} {x : X.space} {c : AdaptedChart D x}
    {V : Set X.space} {p m : ℕ} (a : LocalLogExpression c V p m) :
    ∀ n : ℕ, LocalLogExpression c V p (m+n)
  | 0 => a
  | n+1 => .increase (raise a n)

private theorem raise_evaluate {N : ℕ} {D : Fin N → Set X.space} {x : X.space}
    {c : AdaptedChart D x} {V : Set X.space} {p m : ℕ}
    (a : LocalLogExpression c V p m) (n : ℕ) (z : Coordinates X) :
    (raise a n).evaluate z = a.evaluate z := by
  induction n with
  | zero => rfl
  | succ n hn => exact hn

theorem membership_mono (D : SimpleNormalCrossingDivisor X) (V : Set X.space) (p : ℕ)
    {m n : ℤ} (h : m ≤ n) {a : LogarithmicForm D V p} (ha : LogWeightMembership D V p m a) :
    LogWeightMembership D V p n a := by
  by_cases hm : m < 0
  · rw [LogWeightMembership,if_pos hm] at ha
    rw [ha]
    exact (logWeightSubmodule D V p n).zero_mem
  have hn : ¬ n < 0 := by omega
  rw [LogWeightMembership,if_neg hm] at ha
  rw [LogWeightMembership,if_neg hn]
  intro x hx
  obtain ⟨c,O,hxO,hc,e,he⟩ := ha x hx
  have hnat : m.toNat ≤ n.toNat := Int.toNat_le_toNat h
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hnat
  have ee : ∃ f : LocalLogExpression c (V ∩ (O : Set X.space)) p n.toNat,
      ∀ z, f.evaluate z = e.evaluate z := by
    rw [hk]
    exact ⟨raise e k,raise_evaluate e k⟩
  obtain ⟨f,hf⟩ := ee
  exact ⟨c,O,hxO,hc,f,fun z hz => (he z hz).trans (hf z).symm⟩

end CodexLogWeightOrderProof

#print axioms CodexLocalLogExpressionDifferential.analytic
#print axioms CodexLocalLogExpressionDifferential.derivative
#print axioms CodexLocalLogExpressionDifferential.derivative_evaluate
#print axioms CodexLogWeightDifferentialClosure.membership
#print axioms CodexLogWeightOrderProof.membership_mono

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
