import CodexAIGCPetersSteenbrinkCh04Foundations
import CodexAIGCAlternatingRightSwap
import CodexAIGCHolomorphicLocalScalarProduct

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open TopologicalSpace Filter
open scoped Topology
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.HolomorphicChartOperations
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} {V : Set X.space}

theorem wedge_eq {p q : ℕ} (a : Alt X p) (b : Alt X q) :
    localWedge X a b = ComplexAlternatingWedge.wedge a b := by
  ext v
  exact (localWedge_apply X a b v).trans (ComplexAlternatingWedge.wedge_apply a b v).symm

theorem wedge_right_swap {p : ℕ} (a : Alt X p) (b c : Alt X 1) :
    localWedge X (localWedge X a b) c = - localWedge X (localWedge X a c) b := by
  simp only [wedge_eq]
  exact AlternatingRightSwap.swap_right a b c

def wedge {p q : ℕ} (a : HolomorphicForm X V p) (b : HolomorphicForm X V q) :
    HolomorphicForm X V (p+q) :=
  ⟨fun e z => localWedge X (a.val e z) (b.val e z), by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro e z hz
      change localWedge X (a.val e z) (b.val e z) = 0
      rw [a.property.1.1 e z hz,b.property.1.1 e z hz]
      ext v
      simp [localWedge_apply,wedgeValue]
    · intro e f x hx he hf v
      rw [localWedge_apply,localWedge_apply]
      unfold wedgeValue
      congr 1
      apply Finset.sum_congr rfl
      intro s hs
      rw [a.property.1.2 e f x hx he hf (fun i => v (s (Fin.castAdd q i))),
        b.property.1.2 e f x hx he hf (fun j => v (s (Fin.natAdd p j)))]
    · intro e z hz
      simpa only [wedge_eq] using
        (ComplexAlternatingWedge.analyticAt p q (a.val e z,b.val e z)).comp₂
          (a.property.2 e z hz) (b.property.2 e z hz)⟩

def scalar (e : Chart X) (hV : V ⊆ e.val.source) (q : Coordinates X → ℂ)
    (hq : ∀ y ∈ interior V, AnalyticAt ℂ q (e.val y)) : HolomorphicForm X V 0 := by
  let E := (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Coordinates X) ℂ (Fin 0)).toContinuousLinearEquiv
  refine ⟨fun f z => if z ∈ chartDomain X V f then E (q (e.val (f.val.symm z))) else 0,?_⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro f z hz
    exact if_neg hz
  · intro f g y hy hf hg v
    have hfy : f.val y ∈ chartDomain X V f :=
      ⟨f.val.map_source hf,by simpa only [Set.mem_preimage,f.val.left_inv hf] using hy⟩
    have hgy : g.val y ∈ chartDomain X V g :=
      ⟨g.val.map_source hg,by simpa only [Set.mem_preimage,g.val.left_inv hg] using hy⟩
    change (if f.val y ∈ chartDomain X V f then E (q (e.val (f.val.symm (f.val y)))) else 0) v =
      (if g.val y ∈ chartDomain X V g then E (q (e.val (g.val.symm (g.val y)))) else 0) _
    rw [if_pos hfy,if_pos hgy,f.val.left_inv hf,g.val.left_inv hg]
    rfl
  · intro f z hz
    have hey := hV (interior_subset hz.2)
    have ht := X.analytic_transition f.val f.property e.val e.property z ⟨hz.1,hey⟩
    have hq' : AnalyticAt ℂ (fun w : Coordinates X => q (e.val (f.val.symm w))) z :=
      AnalyticAt.comp (g := q) (f := fun w : Coordinates X => e.val (f.val.symm w))
        (hq _ hz.2) ht
    have ha : AnalyticAt ℂ (fun w : Coordinates X => E (q (e.val (f.val.symm w)))) z :=
      (E.toContinuousLinearMap.analyticAt _).comp hq'
    apply ha.congr
    filter_upwards [(f.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz] with w hw
    exact (if_pos hw).symm

theorem scalar_formula (e : Chart X) (hV : V ⊆ e.val.source) (q : Coordinates X → ℂ)
    (hq : ∀ y ∈ interior V, AnalyticAt ℂ q (e.val y))
    (z : Coordinates X) (hz : z ∈ chartDomain X V e) :
    (scalar e hV q hq).val e z =
      ContinuousAlternatingMap.constOfIsEmpty ℂ (Coordinates X) (Fin 0) (q z) := by
  change (if z ∈ chartDomain X V e then _ else _) = _
  rw [if_pos hz,e.val.right_inv hz.1]
  rfl

theorem derivative_formula (e : Chart X) (hV : V ⊆ e.val.source) (q : Coordinates X → ℂ)
    (hq : ∀ y ∈ interior V, AnalyticAt ℂ q (e.val y))
    (z : Coordinates X) (hz : z ∈ chartDomain X V e) :
    (formDerivative X V 0 (scalar e hV q hq)).val e z =
      ContinuousAlternatingMap.ofSubsingleton ℂ (Coordinates X) ℂ (0 : Fin 1) (fderiv ℂ q z) := by
  have he : (scalar e hV q hq).val e =ᶠ[nhds z]
      (fun w => ContinuousAlternatingMap.constOfIsEmpty ℂ (Coordinates X) (Fin 0) (q w)) := by
    filter_upwards [(e.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz] with w hw
    exact scalar_formula e hV q hq w hw
  change (if z ∈ chartDomain X V e then extDeriv ((scalar e hV q hq).val e) z else 0) = _
  rw [if_pos hz,he.extDeriv_eq,extDeriv_constOfIsEmpty]

def dlog (e : Chart X) (hV : V ⊆ e.val.source) (q : Coordinates X → ℂ)
    (hq : ∀ y ∈ interior V, AnalyticAt ℂ q (e.val y))
    (hn : ∀ y ∈ interior V, q (e.val y) ≠ 0) : HolomorphicForm X V 1 :=
  HolomorphicLocalScalarProduct.form e hV (fun z => (q z)⁻¹)
    (fun y hy => (hq y hy).inv (hn y hy)) (formDerivative X V 0 (scalar e hV q hq))

theorem dlog_formula (e : Chart X) (hV : V ⊆ e.val.source) (q : Coordinates X → ℂ)
    (hq : ∀ y ∈ interior V, AnalyticAt ℂ q (e.val y))
    (hn : ∀ y ∈ interior V, q (e.val y) ≠ 0)
    (z : Coordinates X) (hz : z ∈ chartDomain X V e) :
    (dlog e hV q hq hn).val e z = (q z)⁻¹ •
      ContinuousAlternatingMap.ofSubsingleton ℂ (Coordinates X) ℂ (0 : Fin 1) (fderiv ℂ q z) := by
  rw [dlog,HolomorphicLocalScalarProduct.formula,derivative_formula,
    e.val.right_inv hz.1] <;> exact hz

end CodexAIGC.HolomorphicChartOperations
