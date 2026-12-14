import CodexAIGCAnalyticImmersionAtlas

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace
namespace CodexAIGC.AnalyticImmersionPresentation
open MixedHodge.PetersSteenbrink.Ch04 AnalyticImmersionAtlas
variable {T : TopCat} {X : AnalyticManifold} {f : T ⟶ X.space} {m : ℕ}
  [T2Space T] [SecondCountableTopology T]
  (patches : T → Patch f m) (hp : ∀ y, y ∈ (patches y).chart.source)

def selectedChart (x : T) : Chart (AnalyticImmersionAtlas.manifold patches hp) :=
  ⟨(patches x).chart,
    AnalyticAtlasCompletion.base_compatible (base patches) (base_transition patches)
      (patches x).chart ⟨x,rfl⟩⟩

theorem holomorphic (e : Chart (AnalyticImmersionAtlas.manifold patches hp)) (g : Chart X) :
    AnalyticOnNhd ℂ (fun z => g.val (f (e.val.symm z)))
      (e.val.target ∩ e.val.symm ⁻¹' f ⁻¹' g.val.source) :=
  all_charts patches hp e.val e.property g

theorem derivative (x : T) : Function.Injective (fderiv ℂ
    (fun z => (patches x).ambient.val (f ((selectedChart patches hp x).val.symm z)))
      ((selectedChart patches hp x).val x)) := by
  change Function.Injective (fderiv ℂ (fun z : Fin m → ℂ =>
    (patches x).ambient.val (f ((patches x).chart.symm z))) ((patches x).chart x))
  rw [immersion_derivative (patches x) x (hp x)]
  exact (patches x).embed_injective

end CodexAIGC.AnalyticImmersionPresentation
