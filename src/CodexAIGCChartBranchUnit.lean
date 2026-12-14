import CodexAIGCChartEquationRatio
import CodexAIGCAnalyticCoordinateUnit

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open Filter
open scoped Topology
namespace CodexAIGC.ChartBranchUnit
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} {A B J : Type} [Fintype A] [Fintype B] [Fintype J]

omit [Fintype A] [Fintype J] in
theorem exists_unit (e f : Chart X) (ia : A → Fin X.dimension) (ib : B → Fin X.dimension)
    (la : A ↪ J) (lb : B ↪ J) (D : J → Set X.space)
    (x : X.space) (he : x ∈ e.val.source) (hf : x ∈ f.val.source)
    (ha : ∀ j y, y ∈ e.val.source → (y ∈ D j ↔ ∃ a,la a=j ∧ e.val y (ia a)=0))
    (hb : ∀ j y, y ∈ f.val.source → (y ∈ D j ↔ ∃ b,lb b=j ∧ f.val y (ib b)=0))
    (b : B) (hzero : f.val x (ib b)=0) :
    ∃ a : A,la a=lb b ∧ e.val x (ia a)=0 ∧
      ∃ u : Coordinates X → ℂ,AnalyticAt ℂ u (e.val x) ∧ u (e.val x)≠0 ∧
        (fun z => f.val (e.val.symm z) (ib b)) =ᶠ[𝓝 (e.val x)] (fun z => z (ia a)*u z) := by
  have hxD : x ∈ D (lb b) := (hb (lb b) x hf).mpr ⟨b,rfl,hzero⟩
  obtain ⟨a,hab,haz⟩ := (ha (lb b) x he).mp hxD
  let z0 := e.val x
  have hz0 : z0 ∈ e.val.target ∩ e.val.symm ⁻¹' f.val.source := by
    refine ⟨e.val.map_source he,?_⟩
    change e.val.symm (e.val x) ∈ f.val.source
    rw [e.val.left_inv he]
    exact hf
  have ho : IsOpen (e.val.target ∩ e.val.symm ⁻¹' f.val.source) :=
    e.val.isOpen_inter_preimage_symm f.val.open_source
  have hv : ∀ᶠ z in 𝓝 z0,z (ia a)=0 → f.val (e.val.symm z) (ib b)=0 := by
    filter_upwards [ho.mem_nhds hz0] with z hz hza
    have hey := e.val.map_target hz.1
    have hx' : e.val.symm z ∈ D (lb b) := (ha (lb b) (e.val.symm z) hey).mpr
      ⟨a,hab,by simpa only [e.val.right_inv hz.1] using hza⟩
    obtain ⟨b',hbb,hbz⟩ := (hb (lb b) (e.val.symm z) hz.2).mp hx'
    have hbe : b'=b := lb.injective hbb
    subst b'
    exact hbz
  obtain ⟨u,hu,hun,hue⟩ := AnalyticCoordinateUnit.exists_unit (ia a) z0 haz
    (ChartEquationRatio.component_analytic e f ib z0 hz0 b) hv
    (ChartEquationRatio.component_derivative_surjective e f ib z0 hz0 b)
  exact ⟨a,hab,haz,u,hu,hun,hue⟩

end CodexAIGC.ChartBranchUnit
