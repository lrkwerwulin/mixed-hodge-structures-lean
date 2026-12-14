import CodexAIGCAdaptedChartSmoothTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace Set
open scoped Manifold ContDiff

namespace CodexAIGC.AdaptedChartFormCoordinates

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms
open AnalyticRealAtlas

variable (X : AnalyticManifold)
local instance : ChartedSpace (Coordinates X) X.space := AnalyticRealAtlas.atlasChartedSpace X
local instance : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := AnalyticRealAtlas.atlasRealManifold X

private abbrev I := 𝓘(ℝ,Coordinates X)
private abbrev NF (V : Opens X.space) (p : ℕ) := SmoothComplexForm (M := V) (I X) p

variable {X} {V : Opens X.space} {U : Opens (Coordinates X)}
  (e : Chart X) (hV : (V : Set X.space) ⊆ e.val.source) (g : V ≃ₜ U)
  (hg : ∀ y : V, (g y).val = e.val y.val)

include hV g hg in
theorem chart_domain : chartDomain X V e = (U : Set (Coordinates X)) := by
  ext z
  constructor
  · intro hz
    let y : V := ⟨e.val.symm z,interior_subset hz.2⟩
    have h : (g y).val = z := (hg y).trans (e.val.right_inv hz.1)
    exact h ▸ (g y).property
  · intro hz
    let y := g.symm (⟨z,hz⟩ : U)
    have h : e.val y.val = z :=
      (hg y).symm.trans (congrArg Subtype.val (g.apply_symm_apply ⟨z,hz⟩))
    refine ⟨h ▸ e.val.map_source (hV y.property),?_⟩
    rw [← h, Set.mem_preimage,e.val.left_inv (hV y.property),V.isOpen.interior_eq]
    exact y.property

def toChart (n : ℕ) :
    NF X V n →ₗ[ℂ] SmoothComplexForm (M := U) (I X) n :=
  complexPullbackLinear (I X) (I X) n (g.symm : U → V)
    (AdaptedChartSmoothTransport.smooth e hV g hg).2

def fromChart (n : ℕ) :
    SmoothComplexForm (M := U) (I X) n →ₗ[ℂ] NF X V n :=
  complexPullbackLinear (I X) (I X) n (g : V → U)
    (AdaptedChartSmoothTransport.smooth e hV g hg).1

theorem to_from (n : ℕ) (a : SmoothComplexForm (M := U) (I X) n) :
    toChart e hV g hg n (fromChart e hV g hg n a) = a := by
  change complexPullback (I X) (I X) (g.symm : U → V) _
    (complexPullback (I X) (I X) (g : V → U) _ a) = a
  rw [← complexPullback_comp]
  simp only [show (g : V → U) ∘ (g.symm : U → V) = id from funext g.apply_symm_apply]
  exact complexPullback_id (I X) a

theorem toChart_injective (n : ℕ) : Function.Injective (toChart e hV g hg n) := by
  intro a b h
  have he := congrArg (fromChart e hV g hg n) h
  have hInv (u : NF X V n) : fromChart e hV g hg n (toChart e hV g hg n u) = u := by
    change complexPullback (I X) (I X) (g : V → U) _
      (complexPullback (I X) (I X) (g.symm : U → V) _ u) = u
    rw [← complexPullback_comp]
    simp only [show (g.symm : U → V) ∘ (g : V → U) = id from funext g.symm_apply_apply]
    exact complexPullback_id (I X) u
  simpa only [hInv] using he

theorem toChart_d {n : ℕ} (a : NF X V n) :
    complexExteriorDerivative (I X) (toChart e hV g hg n a) =
      toChart e hV g hg (n+1) (complexExteriorDerivative (I X) a) :=
  complexExteriorDerivative_pullback (I X) (I X) (g.symm : U → V)
    (AdaptedChartSmoothTransport.smooth e hV g hg).2 a

#print axioms toChart_injective
#print axioms toChart_d

end CodexAIGC.AdaptedChartFormCoordinates
