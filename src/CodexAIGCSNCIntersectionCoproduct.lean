import CodexAIGCSNCIntersectionPatch
import CodexAIGCSigmaImmersionPatch
import CodexAIGCAnalyticImmersionPresentation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace
namespace CodexAIGC.SNCIntersectionCoproduct
open MixedHodge.PetersSteenbrink.Ch04 AnalyticImmersionAtlas
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℕ)

abbrev Index := {I : Finset (Fin D.count) // I.card = m}

abbrev component (i : Index D m) := SNCIntersectionPatch.Space D i.val

def maps (i : Index D m) : component D m i ⟶ X.space := SNCIntersectionPatch.inclusion D i.val

abbrev Space := SigmaImmersionPatch.Space (component D m)

def map : Space D m ⟶ X.space := SigmaImmersionPatch.map (component D m) (maps D m)

def componentPatch (i : Index D m) (y : component D m i) : Patch (maps D m i) (X.dimension-m) :=
  SigmaImmersionPatch.reindex (SNCIntersectionPatch.patch D i.val y)
    (congrArg (fun r : ℕ => X.dimension-r) i.property)

theorem component_covers (i : Index D m) (y : component D m i) :
    y ∈ (componentPatch D m i y).chart.source := by
  change y ∈ (SigmaImmersionPatch.reindex (SNCIntersectionPatch.patch D i.val y)
    (congrArg (fun r : ℕ => X.dimension-r) i.property)).chart.source
  rw [SigmaImmersionPatch.reindex_source]
  exact SNCIntersectionPatch.covers D i.val y

def patch (y : Space D m) : Patch (map D m) (X.dimension-m) :=
  SigmaImmersionPatch.lift (component D m) (maps D m) y.1 (componentPatch D m y.1 y.2)

theorem covers (y : Space D m) : y ∈ (patch D m y).chart.source :=
  SigmaImmersionPatch.covers (component D m) (maps D m) y.1 (componentPatch D m y.1 y.2) y.2
    (component_covers D m y.1 y.2)

def manifold : AnalyticManifold := AnalyticImmersionAtlas.manifold (patch D m) (covers D m)

def selectedChart (y : Space D m) : Chart (manifold D m) :=
  AnalyticImmersionPresentation.selectedChart (patch D m) (covers D m) y

theorem holomorphic (e : Chart (manifold D m)) (g : Chart X) :
    AnalyticOnNhd ℂ (fun z => g.val (map D m (e.val.symm z)))
      (e.val.target ∩ e.val.symm ⁻¹' (map D m) ⁻¹' g.val.source) :=
  AnalyticImmersionPresentation.holomorphic (patch D m) (covers D m) e g

theorem derivative (y : Space D m) : Function.Injective (fderiv ℂ
    (fun z => (patch D m y).ambient.val (map D m ((selectedChart D m y).val.symm z)))
      ((selectedChart D m y).val y)) :=
  AnalyticImmersionPresentation.derivative (patch D m) (covers D m) y

end CodexAIGC.SNCIntersectionCoproduct
