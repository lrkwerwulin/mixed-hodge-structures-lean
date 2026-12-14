import CodexAIGCAnalyticRealAtlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open TopologicalSpace Set
open scoped Manifold ContDiff

namespace CodexAIGC.AdaptedChartSmoothTransport

open MixedHodge.PetersSteenbrink.Ch04 AnalyticRealAtlas
open MixedHodge.ManifoldDifferentialForms

variable {X : AnalyticManifold}
local instance : ChartedSpace (Coordinates X) X.space := AnalyticRealAtlas.atlasChartedSpace X
local instance : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := AnalyticRealAtlas.atlasRealManifold X

/-- The actual chart homeomorphism restricted to an open coordinate
neighborhood and its inverse are smooth for the inherited real atlases. -/
theorem smooth {V : Opens X.space} {U : Opens (Coordinates X)} (e : Chart X)
    (hV : (V : Set X.space) ⊆ e.val.source) (g : V ≃ₜ U)
    (hg : ∀ y : V, (g y).val = e.val y.val) :
    ContMDiff (𝓘(ℝ,Coordinates X)) (𝓘(ℝ,Coordinates X)) ∞ g ∧
    ContMDiff (𝓘(ℝ,Coordinates X)) (𝓘(ℝ,Coordinates X)) ∞ g.symm := by
  let I := 𝓘(ℝ,Coordinates X)
  have he : e.val ∈ IsManifold.maximalAtlas I ∞ X.space :=
    IsManifold.subset_maximalAtlas e.property
  constructor
  · apply (ContMDiff.subtypeVal_comp_iff (I := I) (I' := I) U g).mp
    change ContMDiff I I ∞ (fun y : V => (g y).val)
    simp_rw [hg]
    have h := contMDiffOn_of_mem_maximalAtlas he
    have hval : ContMDiff I I ∞ (fun y : V => y.val) := contMDiff_subtype_val (I := I)
    exact contMDiffOn_univ.mp (h.comp hval.contMDiffOn (fun y _ => hV y.property))
  · apply (ContMDiff.subtypeVal_comp_iff (I := I) (I' := I) V g.symm).mp
    change ContMDiff I I ∞ (fun z : U => (g.symm z).val)
    have heq (z : U) : e.val (g.symm z).val = z.val :=
      (hg (g.symm z)).symm.trans (congrArg Subtype.val (g.apply_symm_apply z))
    have hTarget (z : U) : z.val ∈ e.val.target :=
      heq z ▸ e.val.map_source (hV (g.symm z).property)
    have hinv (z : U) : (g.symm z).val = e.val.symm z.val :=
      (e.val.left_inv (hV (g.symm z).property)).symm.trans (congrArg e.val.symm (heq z))
    simp_rw [hinv]
    have h := contMDiffOn_symm_of_mem_maximalAtlas he
    have hval : ContMDiff I I ∞ (fun z : U => z.val) := contMDiff_subtype_val (I := I)
    exact contMDiffOn_univ.mp (h.comp hval.contMDiffOn (fun z _ => hTarget z))

#print axioms smooth

end CodexAIGC.AdaptedChartSmoothTransport
