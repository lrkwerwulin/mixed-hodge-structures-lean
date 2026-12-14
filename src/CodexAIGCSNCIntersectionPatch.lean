import CodexAIGCAnalyticImmersionAtlas
import CodexAIGCSubsetAdaptedChart
import CodexAIGCCoordinateSliceFrame
import CodexAIGCZeroSliceChart

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace
namespace CodexAIGC.SNCIntersectionPatch
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))

abbrev Space := TopCat.of {y : X.space | ∀ j ∈ I, y ∈ D.component j}

def inclusion : Space D I ⟶ X.space := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

def localData (x : Space D I) : SubsetAdaptedChart.Data D I x.val :=
  SubsetAdaptedChart.data D I x.val x.property

def bound (x : Space D I) : I.card ≤ X.dimension :=
  (localData D I x).enough.trans (localData D I x).adapted.branches_le

def blockChart (x : Space D I) : OpenPartialHomeomorph X.space
    ((Fin I.card → ℂ) × (Fin (X.dimension-I.card) → ℂ)) :=
  (localData D I x).adapted.chart.val.transHomeomorph (CoordinateSliceFrame.split (bound D I x)).toHomeomorph

theorem equation (x : Space D I) (y : X.space) (hy : y ∈ (blockChart D I x).source) :
    (∀ j ∈ I, y ∈ D.component j) ↔ (blockChart D I x y).1 = 0 := by
  exact (SubsetAdaptedChart.equation D I x.val (localData D I x) y hy).trans
    (CoordinateSliceFrame.first_zero_iff (bound D I x) ((localData D I x).adapted.chart.val y)).symm

def chart (x : Space D I) : OpenPartialHomeomorph (Space D I) (Fin (X.dimension-I.card) → ℂ) :=
  ZeroSliceChart.chart (blockChart D I x) {y : X.space | ∀ j ∈ I, y ∈ D.component j}
    x (equation D I x)

theorem source (x : Space D I) : (chart D I x).source =
    Subtype.val ⁻¹' (localData D I x).adapted.chart.val.source := rfl

theorem coordinate (x y : Space D I) :
    chart D I x y = CoordinateSliceFrame.project (bound D I x)
      ((localData D I x).adapted.chart.val y.val) := rfl

theorem source_image (x y : Space D I) (hy : y ∈ (chart D I x).source) :
    inclusion D I y ∈ (localData D I x).adapted.chart.val.source := hy

theorem embedded_coordinate (x y : Space D I) (hy : y ∈ (chart D I x).source) :
    (localData D I x).adapted.chart.val (inclusion D I y) =
      CoordinateSliceFrame.embed (bound D I x) (chart D I x y) := by
  have hz : (CoordinateSliceFrame.split (bound D I x)
      ((localData D I x).adapted.chart.val y.val)).1 = 0 :=
    (equation D I x y.val hy).mp y.property
  exact (CoordinateSliceFrame.embed_project (bound D I x)
    ((localData D I x).adapted.chart.val y.val) hz).symm

def patch (x : Space D I) : AnalyticImmersionAtlas.Patch (inclusion D I) (X.dimension-I.card) where
  chart := chart D I x
  ambient := (localData D I x).adapted.chart
  embed := CoordinateSliceFrame.embed (bound D I x)
  project := CoordinateSliceFrame.project (bound D I x)
  embed_injective := CoordinateSliceFrame.embed_injective (bound D I x)
  source_image := source_image D I x
  coordinate := embedded_coordinate D I x
  inverse_coordinate y hy := coordinate D I x y

theorem covers (x : Space D I) : x ∈ (patch D I x).chart.source :=
  (localData D I x).adapted.contains

def manifold : AnalyticManifold := AnalyticImmersionAtlas.manifold (patch D I) (covers D I)

def selectedChart (x : Space D I) : Chart (manifold D I) :=
  ⟨(patch D I x).chart,
    AnalyticAtlasCompletion.base_compatible (AnalyticImmersionAtlas.base (patch D I))
      (AnalyticImmersionAtlas.base_transition (patch D I)) (patch D I x).chart ⟨x,rfl⟩⟩

theorem holomorphic (e : Chart (manifold D I)) (g : Chart X) :
    AnalyticOnNhd ℂ (fun z => g.val (inclusion D I (e.val.symm z)))
      (e.val.target ∩ e.val.symm ⁻¹' (inclusion D I) ⁻¹' g.val.source) :=
  AnalyticImmersionAtlas.all_charts (patch D I) (covers D I) e.val e.property g

theorem derivative (x : Space D I) :
    Function.Injective (fderiv ℂ (fun z => (patch D I x).ambient.val
      (inclusion D I ((selectedChart D I x).val.symm z))) ((selectedChart D I x).val x)) := by
  change Function.Injective (fderiv ℂ (fun z : Fin (X.dimension-I.card) → ℂ =>
    (patch D I x).ambient.val (inclusion D I ((patch D I x).chart.symm z)))
      ((patch D I x).chart x))
  rw [AnalyticImmersionAtlas.immersion_derivative (patch D I x) x (covers D I x)]
  exact (patch D I x).embed_injective

end CodexAIGC.SNCIntersectionPatch
