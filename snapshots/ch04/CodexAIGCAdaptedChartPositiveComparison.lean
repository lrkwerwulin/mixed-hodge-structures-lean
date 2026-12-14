import CodexAIGCAdaptedChartHolomorphicSmoothValues
import CodexAIGCHolomorphicSmoothDifferentialProbe
import CodexAIGCModelOpenComplexFormCoordinates
import CodexAIGCHolomorphicChartRealization
import CodexAIGCModuleCyclesQuasiIso
import CodexAIGCAdaptedChartFormCoordinates

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace Set
open scoped Manifold ContDiff

namespace CodexAIGC.AdaptedChartPositiveComparison

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms
open AnalyticRealAtlas ModelOpenComplexFormCoordinates AdaptedChartFormCoordinates

variable (X : AnalyticManifold)
local instance : ChartedSpace (Coordinates X) X.space := AnalyticRealAtlas.atlasChartedSpace X
local instance : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := AnalyticRealAtlas.atlasRealManifold X

private abbrev I := 𝓘(ℝ,Coordinates X)
private abbrev NF (V : Opens X.space) (p : ℕ) := SmoothComplexForm (M := V) (I X) p

abbrev holomorphic (V : Opens X.space) (p : ℕ) : ShortComplex (ModuleCat ℂ) where
  X₁ := ModuleCat.of ℂ (HolomorphicForm X V p)
  X₂ := ModuleCat.of ℂ (HolomorphicForm X V (p+1))
  X₃ := ModuleCat.of ℂ (HolomorphicForm X V (p+2))
  f := ModuleCat.ofHom (formDerivative X V p)
  g := ModuleCat.ofHom (formDerivative X V (p+1))
  zero := by
    apply ModuleCat.hom_ext
    exact formDerivative_squared X V p

abbrev smooth (V : Opens X.space) (p : ℕ) : ShortComplex (ModuleCat ℂ) where
  X₁ := ModuleCat.of ℂ (NF X V p)
  X₂ := ModuleCat.of ℂ (NF X V (p+1))
  X₃ := ModuleCat.of ℂ (NF X V (p+2))
  f := ModuleCat.ofHom (complexExteriorDerivativeLinear (M := V) (I X) p)
  g := ModuleCat.ofHom (complexExteriorDerivativeLinear (M := V) (I X) (p+1))
  zero := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact complexExteriorDerivative_squared (I X) a

abbrev compare (V : Opens X.space) (p : ℕ) : holomorphic X V p ⟶ smooth X V p where
  τ₁ := ModuleCat.ofHom (HolomorphicFormSmoothSection.linear X V p)
  τ₂ := ModuleCat.ofHom (HolomorphicFormSmoothSection.linear X V (p+1))
  τ₃ := ModuleCat.ofHom (HolomorphicFormSmoothSection.linear X V (p+2))
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact HolomorphicSmoothDifferentialProbe.differential X V p a
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact HolomorphicSmoothDifferentialProbe.differential X V (p+1) a

variable {X} {V : Opens X.space} {U : Opens (Coordinates X)}
  (e : Chart X) (hV : (V : Set X.space) ⊆ e.val.source) (g : V ≃ₜ U)
  (hg : ∀ y : V, (g y).val = e.val y.val)

private abbrev RForm (n : ℕ) := Coordinates X [⋀^Fin n]→L[ℝ] ℂ

include e hV g hg in
set_option maxHeartbeats 4500000 in
/-- Coordinate exactness and generation transport to the original
holomorphic and smooth forms on the adapted open, with their actual map. -/
theorem quasiIso (p : ℕ)
    (hInj : ∀ (a : Coordinates X → Alt X (p+1)),
      AnalyticOnNhd ℂ a U → EqOn (extDeriv a) 0 U →
      ∀ (η : Coordinates X → RForm (X := X) p), ContDiffOn ℝ ∞ η U →
        (∀ z ∈ U, extDeriv η z = (a z).restrictScalars ℝ) →
        ∃ b : Coordinates X → Alt X p, AnalyticOnNhd ℂ b U ∧ EqOn (extDeriv b) a U)
    (hSurj : ∀ a : Coordinates X → RForm (X := X) (p+1),
      ContDiffOn ℝ ∞ a U → EqOn (extDeriv a) 0 U →
      ∃ (b : Coordinates X → Alt X (p+1)) (η : Coordinates X → RForm (X := X) p),
        AnalyticOnNhd ℂ b U ∧ EqOn (extDeriv b) 0 U ∧ ContDiffOn ℝ ∞ η U ∧
        EqOn (extDeriv η) (fun z => a z - (b z).restrictScalars ℝ) U) :
    ShortComplex.QuasiIso (compare X V p) := by
  classical
  have hU := chart_domain e hV g hg
  let t := toChart e hV g hg
  have hValue (n : ℕ) (x : HolomorphicForm X V n) (z : U) :
      t n (HolomorphicFormSmoothSection.form X V n x) z = (x.val e z.val).restrictScalars ℝ :=
    AdaptedChartHolomorphicSmoothValues.pullback_value e hV g hg n x z
  apply ModuleCyclesQuasiIso.quasiIso
  · intro x hx hex
    obtain ⟨η,hη⟩ := hex
    change formDerivative X V (p+1) x = 0 at hx
    change complexExteriorDerivative (I X) η = HolomorphicFormSmoothSection.form X V (p+1) x at hη
    have ha : AnalyticOnNhd ℂ (x.val e) U := hU ▸ x.property.2 e
    have hC : EqOn (extDeriv (x.val e)) 0 U := by
      intro z hz
      have h := congrArg (fun w : HolomorphicForm X V (p+2) => w.val e z) hx
      have hz' : z ∈ chartDomain X V e := hU.symm ▸ hz
      change (if z ∈ chartDomain X V e then extDeriv (x.val e) z else 0) = 0 at h
      rwa [if_pos hz'] at h
    let f := extension U p (t p η)
    have hf : ContDiffOn ℝ ∞ f U := extension_smooth U p (t p η)
    have hfD (z : Coordinates X) (hz : z ∈ U) :
        extDeriv f z = (x.val e z).restrictScalars ℝ := by
      rw [extension_exterior U p (t p η) (⟨z,hz⟩ : U), toChart_d e hV g hg η, hη]
      exact hValue (p+1) x ⟨z,hz⟩
    obtain ⟨b,hb,hbD⟩ := hInj (x.val e) ha hC f hf hfD
    have hb' : AnalyticOnNhd ℂ b (chartDomain X V e) := hU.symm ▸ hb
    refine ⟨HolomorphicChartRealization.form e hV b hb',?_⟩
    apply HolomorphicChartRealization.ext_on_chart e hV
    intro z hz
    exact (HolomorphicChartRealization.derivative_value e hV b hb' z hz).trans (hbD (hU ▸ hz))
  · intro y hy
    change complexExteriorDerivative (I X) y = 0 at hy
    let a := extension U (p+1) (t (p+1) y)
    have ha : ContDiffOn ℝ ∞ a U := extension_smooth U (p+1) (t (p+1) y)
    have hC : EqOn (extDeriv a) 0 U := by
      intro z hz
      rw [extension_exterior U (p+1) (t (p+1) y) (⟨z,hz⟩ : U),toChart_d e hV g hg y,hy,map_zero]
      rfl
    obtain ⟨b,η,hb,hbD,hη,hηD⟩ := hSurj a ha hC
    have hb' : AnalyticOnNhd ℂ b (chartDomain X V e) := hU.symm ▸ hb
    let x := HolomorphicChartRealization.form e hV b hb'
    let z := fromChart e hV g hg p (realize U p η hη)
    refine ⟨x,?_, -z,?_⟩
    · apply HolomorphicChartRealization.ext_on_chart e hV
      intro u hu
      exact (HolomorphicChartRealization.derivative_value e hV b hb' u hu).trans (hbD (hU ▸ hu))
    · change complexExteriorDerivativeLinear (M := V) (I X) p (-z) =
        HolomorphicFormSmoothSection.form X V (p+1) x - y
      rw [map_neg]
      apply toChart_injective e hV g hg (p+1)
      rw [map_neg,map_sub]
      change -t (p+1) (complexExteriorDerivative (I X) z) =
        t (p+1) (HolomorphicFormSmoothSection.form X V (p+1) x) - t (p+1) y
      rw [← toChart_d e hV g hg z,show t p z = realize U p η hη from
        to_from e hV g hg p (realize U p η hη)]
      apply ContMDiffSection.ext
      intro u
      have hxVal : x.val e u.val = b u.val :=
        HolomorphicChartRealization.value e hV b hb' u.val (hU.symm ▸ u.property)
      change -complexExteriorDerivative (I X) (realize U p η hη) u =
        t (p+1) (HolomorphicFormSmoothSection.form X V (p+1) x) u - t (p+1) y u
      rw [realize_exterior,hValue,hxVal]
      have he := hηD u.property
      change extDeriv η u.val = a u.val - (b u.val).restrictScalars ℝ at he
      rw [he]
      change -(extension U (p+1) (t (p+1) y) u.val - (b u.val).restrictScalars ℝ) = _
      rw [extension_value U (p+1) (t (p+1) y) u, neg_sub]

#print axioms quasiIso

end CodexAIGC.AdaptedChartPositiveComparison
