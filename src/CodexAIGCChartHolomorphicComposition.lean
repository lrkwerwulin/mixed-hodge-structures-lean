import CodexAIGCAnalyticImmersionCoordinates

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopologicalSpace
namespace CodexAIGC.ChartHolomorphicComposition
open MixedHodge.PetersSteenbrink.Ch04

theorem comp (X Y Z : AnalyticManifold) (f : X.space ⟶ Y.space) (g : Y.space ⟶ Z.space)
    (hf : AnalyticImmersionCoordinates.Holomorphic f) (hg : AnalyticImmersionCoordinates.Holomorphic g) :
    AnalyticImmersionCoordinates.Holomorphic (f ≫ g) := by
  intro e k z hz
  obtain ⟨j,hj,hy⟩ := Y.covers (f (e.val.symm z))
  let j' : Chart Y := ⟨j,hj⟩
  let φ : Coordinates X → Coordinates Y := fun w => j (f (e.val.symm w))
  let ψ : Coordinates Y → Coordinates Z := fun w => k.val (g (j.symm w))
  have hφ : AnalyticAt ℂ φ z := hf e j' z ⟨hz.1,hy⟩
  have hψ : AnalyticAt ℂ ψ (φ z) := by
    apply hg j' k
    refine ⟨j.map_source hy,?_⟩
    change g (j.symm (j (f (e.val.symm z)))) ∈ k.val.source
    rw [j.left_inv hy]
    exact hz.2
  have heq : (fun w => ψ (φ w)) =ᶠ[nhds z]
      (fun w => k.val ((f ≫ g) (e.val.symm w))) := by
    have hopen : IsOpen (e.val.target ∩ e.val.symm ⁻¹' f ⁻¹' j.source) :=
      e.val.isOpen_inter_preimage_symm (j.open_source.preimage f.hom.continuous)
    filter_upwards [hopen.mem_nhds ⟨hz.1,hy⟩] with w hw
    dsimp [φ,ψ]
    rw [j.left_inv hw.2]
  exact (hψ.comp hφ).congr heq

end CodexAIGC.ChartHolomorphicComposition
