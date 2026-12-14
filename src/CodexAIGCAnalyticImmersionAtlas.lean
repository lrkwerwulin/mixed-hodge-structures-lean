import CodexAIGCAnalyticAtlasCompletion

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Filter
open scoped Topology
namespace CodexAIGC.AnalyticImmersionAtlas
open MixedHodge.PetersSteenbrink.Ch04
abbrev E (n : ℕ) := Fin n → ℂ
variable {T : TopCat} {X : AnalyticManifold} (f : T ⟶ X.space) (m : ℕ)

structure Patch where
  chart : OpenPartialHomeomorph T (E m)
  ambient : Chart X
  embed : E m →L[ℂ] Coordinates X
  project : Coordinates X →L[ℂ] E m
  embed_injective : Function.Injective embed
  source_image : ∀ y ∈ chart.source, f y ∈ ambient.val.source
  coordinate : ∀ y ∈ chart.source, ambient.val (f y) = embed (chart y)
  inverse_coordinate : ∀ y ∈ chart.source, chart y = project (ambient.val (f y))

variable {f m}

theorem embedded_value (P : Patch f m) (z : E m) (hz : z ∈ P.chart.target) :
    P.ambient.val (f (P.chart.symm z)) = P.embed z := by
  rw [P.coordinate _ (P.chart.map_target hz),P.chart.right_inv hz]

theorem inverse_value (P : Patch f m) (z : E m) (hz : z ∈ P.chart.target) :
    P.ambient.val.symm (P.embed z) = f (P.chart.symm z) := by
  rw [← embedded_value P z hz]
  exact P.ambient.val.left_inv (P.source_image _ (P.chart.map_target hz))

theorem transition (P Q : Patch f m) :
    AnalyticOnNhd ℂ (fun z => Q.chart (P.chart.symm z))
      (P.chart.target ∩ P.chart.symm ⁻¹' Q.chart.source) := by
  intro z hz
  have hp := P.chart.map_target hz.1
  have he := embedded_value P z hz.1
  have hza : P.embed z ∈ P.ambient.val.target ∩ P.ambient.val.symm ⁻¹' Q.ambient.val.source := by
    rw [← he]
    refine ⟨P.ambient.val.map_source (P.source_image _ hp),?_⟩
    change P.ambient.val.symm (P.ambient.val (f (P.chart.symm z))) ∈ Q.ambient.val.source
    rw [P.ambient.val.left_inv (P.source_image _ hp)]
    exact Q.source_image _ hz.2
  have ha := X.analytic_transition P.ambient.val P.ambient.property
    Q.ambient.val Q.ambient.property (P.embed z) hza
  have hb : AnalyticAt ℂ (fun w : E m => Q.ambient.val (P.ambient.val.symm (P.embed w))) z :=
    AnalyticAt.comp (g := fun w : Coordinates X => Q.ambient.val (P.ambient.val.symm w))
      (f := fun w : E m => P.embed w) ha (P.embed.analyticAt z)
  have hc : AnalyticAt ℂ (fun w : E m => Q.project
      (Q.ambient.val (P.ambient.val.symm (P.embed w)))) z :=
    AnalyticAt.comp (g := fun w : Coordinates X => Q.project w)
      (f := fun w : E m => Q.ambient.val (P.ambient.val.symm (P.embed w)))
      (Q.project.analyticAt _) hb
  apply hc.congr
  filter_upwards [(P.chart.isOpen_inter_preimage_symm Q.chart.open_source).mem_nhds hz] with w hw
  rw [inverse_value P w hw.1]
  exact (Q.inverse_coordinate _ hw.2).symm

theorem immersion_derivative (P : Patch f m) (y : T) (hy : y ∈ P.chart.source) :
    fderiv ℂ (fun z => P.ambient.val (f (P.chart.symm z))) (P.chart y) = P.embed := by
  have he : (fun z : E m => P.ambient.val (f (P.chart.symm z))) =ᶠ[𝓝 (P.chart y)] P.embed := by
    filter_upwards [P.chart.open_target.mem_nhds (P.chart.map_source hy)] with z hz
    exact embedded_value P z hz
  rw [he.fderiv_eq]
  exact P.embed.fderiv

def base (patches : T → Patch f m) : Set (OpenPartialHomeomorph T (E m)) :=
  Set.range (fun y => (patches y).chart)

theorem cover (patches : T → Patch f m) (hp : ∀ y, y ∈ (patches y).chart.source) :
    ∀ y : T, ∃ g ∈ base patches, y ∈ g.source :=
  fun y => ⟨(patches y).chart,⟨y,rfl⟩,hp y⟩

theorem base_transition (patches : T → Patch f m) :
    ∀ e ∈ base patches, ∀ g ∈ base patches,
      AnalyticOnNhd ℂ (fun z => g (e.symm z)) (e.target ∩ e.symm ⁻¹' g.source) := by
  rintro _ ⟨y,rfl⟩ _ ⟨w,rfl⟩
  exact transition (patches y) (patches w)

def manifold [T2Space T] [SecondCountableTopology T]
    (patches : T → Patch f m) (hp : ∀ y, y ∈ (patches y).chart.source) : AnalyticManifold :=
  AnalyticAtlasCompletion.manifold T m (base patches) (cover patches hp) (base_transition patches)

theorem all_charts (patches : T → Patch f m) (hp : ∀ y, y ∈ (patches y).chart.source)
    (e : OpenPartialHomeomorph T (E m)) (he : AnalyticAtlasCompletion.Compatible (base patches) e)
    (g : Chart X) : AnalyticOnNhd ℂ (fun z => g.val (f (e.symm z)))
      (e.target ∩ e.symm ⁻¹' f ⁻¹' g.val.source) := by
  intro z hz
  let P := patches (e.symm z)
  have hy : e.symm z ∈ P.chart.source := hp _
  have hP : P.chart ∈ base patches := ⟨e.symm z,rfl⟩
  have ha : AnalyticAt ℂ (fun w => P.chart (e.symm w)) z := (he P.chart hP).1 z ⟨hz.1,hy⟩
  have hPcoord := P.coordinate (e.symm z) hy
  have hza : P.embed (P.chart (e.symm z)) ∈
      P.ambient.val.target ∩ P.ambient.val.symm ⁻¹' g.val.source := by
    rw [← hPcoord]
    refine ⟨P.ambient.val.map_source (P.source_image _ hy),?_⟩
    change P.ambient.val.symm (P.ambient.val (f (e.symm z))) ∈ g.val.source
    rw [P.ambient.val.left_inv (P.source_image _ hy)]
    exact hz.2
  have hb := X.analytic_transition P.ambient.val P.ambient.property g.val g.property _ hza
  have hc : AnalyticAt ℂ (fun w : E m => P.embed (P.chart (e.symm w))) z :=
    AnalyticAt.comp (g := fun w : E m => P.embed w)
      (f := fun w : E m => P.chart (e.symm w)) (P.embed.analyticAt _) ha
  have hd : AnalyticAt ℂ (fun w : E m => g.val
      (P.ambient.val.symm (P.embed (P.chart (e.symm w))))) z :=
    AnalyticAt.comp (g := fun w : Coordinates X => g.val (P.ambient.val.symm w))
      (f := fun w : E m => P.embed (P.chart (e.symm w))) hb hc
  apply hd.congr
  filter_upwards [(e.isOpen_inter_preimage_symm P.chart.open_source).mem_nhds ⟨hz.1,hy⟩] with w hw
  rw [← P.coordinate _ hw.2,P.ambient.val.left_inv (P.source_image _ hw.2)]

end CodexAIGC.AnalyticImmersionAtlas
