import CodexAIGCPetersSteenbrinkCh04Foundations
import CodexAIGCAnalyticAlternatingPullback

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Filter TopologicalSpace
open scoped Topology
attribute [local instance] Classical.propDecidable

namespace CodexAIGC.HolomorphicChartRealization
open MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} {V : Opens X.space} {p : ℕ}
  (e : Chart X) (hV : (V : Set X.space) ⊆ e.val.source)

theorem domain_open (g : Chart X) : IsOpen (chartDomain X V g) :=
  g.val.isOpen_inter_preimage_symm isOpen_interior

theorem value_mem (g : Chart X) {y : X.space} (hy : y ∈ V) (hg : y ∈ g.val.source) :
    g.val y ∈ chartDomain X V g :=
  ⟨g.val.map_source hg, by
    change g.val.symm (g.val y) ∈ interior (V : Set X.space)
    rwa [g.val.left_inv hg, V.isOpen.interior_eq]⟩

include hV in
theorem ext_on_chart {a b : HolomorphicForm X V p}
    (hab : ∀ z ∈ chartDomain X V e, a.val e z = b.val e z) : a = b := by
  apply Subtype.ext
  funext g z
  by_cases hz : z ∈ chartDomain X V g
  · let y := g.val.symm z
    have hy : y ∈ interior (V : Set X.space) := hz.2
    have he : y ∈ e.val.source := hV (interior_subset hy)
    have hg : y ∈ g.val.source := g.val.map_target hz.1
    have ht : e.val y ∈ chartDomain X V e := value_mem e (interior_subset hy) he
    rw [← g.val.right_inv hz.1]
    ext v
    rw [a.property.1.2 g e y hy hg he v, b.property.1.2 g e y hy hg he v, hab _ ht]
  · rw [a.property.1.1 g z hz, b.property.1.1 g z hz]

private def transition (g : Chart X) (z : Coordinates X) : Coordinates X :=
  e.val (g.val.symm z)

variable (a : Coordinates X → Alt X p)

def raw (g : Chart X) (z : Coordinates X) : Alt X p :=
  if z ∈ chartDomain X V g then
    (a (transition e g z)).compContinuousLinearMap (fderiv ℂ (transition e g) z)
  else 0

include hV in
theorem compatible : FormCompatible X V p (raw (V := V) e a) := by
  constructor
  · intro g z hz
    exact if_neg hz
  · intro g k y hy hg hk v
    have hV' : y ∈ V := interior_subset hy
    rw [raw, raw, if_pos (value_mem g hV' hg), if_pos (value_mem k hV' hk)]
    unfold transition
    rw [g.val.left_inv hg, k.val.left_inv hk]
    let φ := transition k g
    let ψ := transition e k
    have hφ : AnalyticAt ℂ φ (g.val y) := by
      apply X.analytic_transition g.val g.property k.val k.property
      exact ⟨g.val.map_source hg, by simpa only [Set.mem_preimage, g.val.left_inv hg] using hk⟩
    have he : y ∈ e.val.source := hV hV'
    have hψ : AnalyticAt ℂ ψ (k.val y) := by
      apply X.analytic_transition k.val k.property e.val e.property
      exact ⟨k.val.map_source hk, by simpa only [Set.mem_preimage, k.val.left_inv hk] using he⟩
    have hv : φ (g.val y) = k.val y := congrArg k.val (g.val.left_inv hg)
    have hcomp : (ψ ∘ φ) =ᶠ[nhds (g.val y)] transition e g := by
      have hmem : g.val y ∈ g.val.target ∩ g.val.symm ⁻¹' k.val.source :=
        ⟨g.val.map_source hg, by simpa only [Set.mem_preimage, g.val.left_inv hg] using hk⟩
      filter_upwards [(g.val.isOpen_inter_preimage_symm k.val.open_source).mem_nhds hmem] with w hw
      exact congrArg e.val (k.val.left_inv hw.2)
    have hψ' : AnalyticAt ℂ ψ (φ (g.val y)) := hv.symm ▸ hψ
    have h := hcomp.fderiv_eq.symm.trans
      ((hψ'.differentiableAt.hasFDerivAt.comp (g.val y) hφ.differentiableAt.hasFDerivAt).fderiv)
    rw [hv] at h
    change fderiv ℂ (fun z => e.val (g.val.symm z)) (g.val y) =
      (fderiv ℂ (fun z => e.val (k.val.symm z)) (k.val y)).comp
        (fderiv ℂ (fun z => k.val (g.val.symm z)) (g.val y)) at h
    rw [h]
    rfl

include hV in
theorem analytic (ha : AnalyticOnNhd ℂ a (chartDomain X V e)) (g : Chart X) :
    AnalyticOnNhd ℂ (raw (V := V) e a g) (chartDomain X V g) := by
  intro z hz
  have hy : g.val.symm z ∈ V := interior_subset hz.2
  have hey : g.val.symm z ∈ e.val.source := hV hy
  have ht : AnalyticAt ℂ (transition e g) z :=
    X.analytic_transition g.val g.property e.val e.property z ⟨hz.1, hey⟩
  have hval : transition e g z ∈ chartDomain X V e := value_mem e hy hey
  have hcomp : AnalyticAt ℂ (fun w => a (transition e g w)) z := (ha _ hval).comp ht
  apply (AnalyticAlternatingPullback.analyticAt p hcomp ht.fderiv).congr
  filter_upwards [(domain_open (V := V) g).mem_nhds hz] with w hw
  exact (if_pos hw).symm

def form (ha : AnalyticOnNhd ℂ a (chartDomain X V e)) : HolomorphicForm X V p :=
  ⟨raw e a, compatible e hV a, analytic e hV a ha⟩

theorem value (ha : AnalyticOnNhd ℂ a (chartDomain X V e)) (z : Coordinates X)
    (hz : z ∈ chartDomain X V e) : (form e hV a ha).val e z = a z := by
  change raw (V := V) e a e z = a z
  rw [raw, if_pos hz]
  have he : transition e e =ᶠ[nhds z] id := by
    filter_upwards [e.val.open_target.mem_nhds hz.1] with w hw
    exact e.val.right_inv hw
  have hD : fderiv ℂ (transition e e) z = ContinuousLinearMap.id ℂ (Coordinates X) :=
    he.fderiv_eq.trans (hasFDerivAt_id z).fderiv
  rw [hD]
  change (a (e.val (e.val.symm z))).compContinuousLinearMap _ = a z
  rw [e.val.right_inv hz.1]
  rfl

theorem derivative_value (ha : AnalyticOnNhd ℂ a (chartDomain X V e)) (z : Coordinates X)
    (hz : z ∈ chartDomain X V e) :
    (formDerivative X V p (form e hV a ha)).val e z = extDeriv a z := by
  have he : (form e hV a ha).val e =ᶠ[nhds z] a := by
    filter_upwards [(domain_open (V := V) e).mem_nhds hz] with w hw
    exact value e hV a ha w hw
  change (if z ∈ chartDomain X V e then extDeriv ((form e hV a ha).val e) z else 0) =
    extDeriv a z
  exact (if_pos hz).trans he.extDeriv_eq

end CodexAIGC.HolomorphicChartRealization

#print axioms CodexAIGC.HolomorphicChartRealization.derivative_value
