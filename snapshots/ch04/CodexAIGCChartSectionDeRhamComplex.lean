import CodexAIGCPuncturedHolomorphicSmoothForms

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Set
open scoped Manifold ContDiff ZeroObject

namespace CodexAIGC.ChartSectionDeRhamComplex

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms AnalyticRealAtlas

variable (X : AnalyticManifold)
local instance : ChartedSpace (Coordinates X) X.space := AnalyticRealAtlas.atlasChartedSpace X
local instance : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := AnalyticRealAtlas.atlasRealManifold X

def holomorphic (V : Opens X.space) : CochainComplex (ModuleCat ℂ) ℕ :=
  CochainComplex.of
    (fun p => ModuleCat.of ℂ (HolomorphicForm X V p))
    (fun p => ModuleCat.ofHom (formDerivative X V p))
    (by
      intro p
      apply ModuleCat.hom_ext
      exact formDerivative_squared X V p)

def smooth (V : Opens X.space) : CochainComplex (ModuleCat ℂ) ℕ :=
  CochainComplex.of
    (fun p => ModuleCat.of ℂ (SmoothComplexForm (M := V) (𝓘(ℝ,Coordinates X)) p))
    (fun p => ModuleCat.ofHom (complexExteriorDerivativeLinear (M := V) (𝓘(ℝ,Coordinates X)) p))
    (by
      intro p
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      exact complexExteriorDerivative_squared (𝓘(ℝ,Coordinates X)) a)

def compare (V : Opens X.space) : holomorphic X V ⟶ smooth X V :=
  CochainComplex.ofHom
    (fun p => ModuleCat.ofHom (HolomorphicFormSmoothSection.linear X V p))
    (by
      intro p
      simp only [holomorphic,smooth,CochainComplex.of_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      exact HolomorphicSmoothDifferentialProbe.differential X V p a)

#print axioms compare

end CodexAIGC.ChartSectionDeRhamComplex
