import CodexAIGCPetersSteenbrinkCh04Foundations
import Mathlib.Analysis.Analytic.Constructions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Filter
open scoped Topology
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.HolomorphicLocalScalarProduct
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} {V : Set X.space} {p : ℕ}
  (e : Chart X) (hV : V ⊆ e.val.source) (q : Coordinates X → ℂ)
  (hq : ∀ y ∈ interior V, AnalyticAt ℂ q (e.val y))
  (a : HolomorphicForm X V p)

def raw (f : Chart X) (z : Coordinates X) : Alt X p :=
  if z ∈ chartDomain X V f then q (e.val (f.val.symm z)) • a.val f z else 0

theorem compatible : FormCompatible X V p (raw e q a) := by
  constructor
  · intro f z hz
    exact if_neg hz
  · intro f g y hy hf hg v
    have hfy : f.val y ∈ chartDomain X V f :=
      ⟨f.val.map_source hf,by simpa only [Set.mem_preimage,f.val.left_inv hf] using hy⟩
    have hgy : g.val y ∈ chartDomain X V g :=
      ⟨g.val.map_source hg,by simpa only [Set.mem_preimage,g.val.left_inv hg] using hy⟩
    change (if f.val y ∈ chartDomain X V f then
      q (e.val (f.val.symm (f.val y))) • a.val f (f.val y) else 0) v =
      (if g.val y ∈ chartDomain X V g then
      q (e.val (g.val.symm (g.val y))) • a.val g (g.val y) else 0) _
    rw [if_pos hfy,if_pos hgy,f.val.left_inv hf,g.val.left_inv hg]
    change q (e.val y) * a.val f (f.val y) v = q (e.val y) * a.val g (g.val y) _
    rw [a.property.1.2 f g y hy hf hg v]

include hV hq in
theorem analytic (f : Chart X) : AnalyticOnNhd ℂ (raw e q a f) (chartDomain X V f) := by
  intro z hz
  have hy : f.val.symm z ∈ interior V := hz.2
  have hey : f.val.symm z ∈ e.val.source := hV (interior_subset hy)
  have ht := X.analytic_transition f.val f.property e.val e.property z ⟨hz.1,hey⟩
  have hc : AnalyticAt ℂ (fun w : Coordinates X => q (e.val (f.val.symm w))) z :=
    AnalyticAt.comp (g := q) (f := fun w : Coordinates X => e.val (f.val.symm w))
      (hq _ hy) ht
  have ha := a.property.2 f z hz
  have hh : AnalyticAt ℂ (fun w => q (e.val (f.val.symm w)) • a.val f w) z := hc.smul ha
  have ho : IsOpen (chartDomain X V f) :=
    f.val.isOpen_inter_preimage_symm isOpen_interior
  apply hh.congr
  filter_upwards [ho.mem_nhds hz] with w hw
  exact (if_pos hw).symm

def form : HolomorphicForm X V p :=
  ⟨raw e q a,compatible e q a,analytic e hV q hq a⟩

theorem formula (f : Chart X) (z : Coordinates X) (hz : z ∈ chartDomain X V f) :
    (form e hV q hq a).val f z = q (e.val (f.val.symm z)) • a.val f z := if_pos hz

theorem scalar_eq_in_chart {U W : Set X.space} (b : HolomorphicForm X U p)
    (a : HolomorphicForm X W p) (f g : Chart X) (y : X.space)
    (hyU : y ∈ interior U) (hyW : y ∈ interior W)
    (hyf : y ∈ f.val.source) (hyg : y ∈ g.val.source) (r : ℂ)
    (he : b.val f (f.val y) = r • a.val f (f.val y)) :
    b.val g (g.val y) = r • a.val g (g.val y) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [b.property.1.2 g f y hyU hyg hyf v]
  change b.val f (f.val y) _ = r * a.val g (g.val y) v
  rw [he]
  change r * a.val f (f.val y) _ = r * a.val g (g.val y) v
  rw [a.property.1.2 g f y hyW hyg hyf v]

end CodexAIGC.HolomorphicLocalScalarProduct
