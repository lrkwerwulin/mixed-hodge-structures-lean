import CodexAIGCAnalyticRealAtlasCore
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! Smooth forms of bidegree (p,q) on the real manifold underlying the
specified complex atlas, and the two type components of its actual d. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory Ch04 AnalyticRealAtlas ManifoldDifferentialForms

local instance (X : AnalyticManifold) : ChartedSpace (Coordinates X) X.space := atlasChartedSpace X
local instance (X : AnalyticManifold) : IsManifold (𝓘(ℝ, Coordinates X)) ∞ X.space := atlasRealManifold X

/-- The actual smooth complex-valued de Rham complex of the analytic atlas. -/
def smoothDeRham (X : AnalyticManifold) : CochainComplex (ModuleCat ℂ) ℕ :=
  complexManifoldDeRhamComplex (M := X.space) (𝓘(ℝ, Coordinates X))

/-- On n-forms the sum of inserting J in one argument at a time has
eigenvalue (p−q)i on the (p,q) summand, where q=n−p. -/
def IsSmoothBidegree (X : AnalyticManifold) (n p : ℕ) (a : (smoothDeRham X).X n) : Prop :=
  p ≤ n ∧ ∀ (x : X.space) (v : Fin n → Coordinates X),
    let α : SmoothComplexForm (M := X.space) (𝓘(ℝ, Coordinates X)) n := a
    ∑ j : Fin n, α x (Function.update v j (Complex.I • v j)) =
      (((2 : ℂ) * p - n) * Complex.I) * α x v

/-- The actual complex vector space of smooth type (p,n−p) forms. -/
def smoothBidegree (X : AnalyticManifold) (n : ℕ) (p : Fin (n+1)) :
    Submodule ℂ ((smoothDeRham X).X n) where
  carrier := {a | IsSmoothBidegree X n p a}
  zero_mem' := by sorry
  add_mem' := by sorry
  smul_mem' := by sorry

/-- The bidegrees decompose the actual space of smooth forms. -/
theorem smoothBidegrees_isInternal (X : AnalyticManifold) (n : ℕ) :
    DirectSum.IsInternal (smoothBidegree X n) := by
  sorry

/-- The standard linear projection is characterized on the actual
bidegree summands, which decompose the whole carrier. -/
theorem exists_smoothBidegreeProjection (X : AnalyticManifold) (n : ℕ) (p : Fin (n+1)) :
    ∃ P : (smoothDeRham X).X n →ₗ[ℂ] smoothBidegree X n p,
        ∀ (q : Fin (n+1)) (a : smoothBidegree X n q),
          (P a.val).val = if p=q then a.val else 0 := by
  sorry

def smoothBidegreeProjection (X : AnalyticManifold) (n : ℕ) (p : Fin (n+1)) :=
  Classical.choose (exists_smoothBidegreeProjection X n p)

/-- The (0,1) part of the actual exterior derivative on forms of type (p,q). -/
def smoothDbar (X : AnalyticManifold) (n : ℕ) (p : Fin (n+1)) :
    smoothBidegree X n p →ₗ[ℂ] smoothBidegree X (n+1) p.castSucc :=
  (smoothBidegreeProjection X (n+1) p.castSucc).comp
    (((smoothDeRham X).d n (n+1)).hom.comp (smoothBidegree X n p).subtype)

/-- The (1,0) part of the actual exterior derivative on forms of type (p,q). -/
def smoothDprime (X : AnalyticManifold) (n : ℕ) (p : Fin (n+1)) :
    smoothBidegree X n p →ₗ[ℂ] smoothBidegree X (n+1) p.succ :=
  (smoothBidegreeProjection X (n+1) p.succ).comp
    (((smoothDeRham X).d n (n+1)).hom.comp (smoothBidegree X n p).subtype)

/-- Closed forms of a fixed bidegree are the kernel of the actual full d. -/
def smoothClosedBidegree (X : AnalyticManifold) (n : ℕ) (p : Fin (n+1)) :
    Submodule ℂ (smoothBidegree X n p) :=
  LinearMap.ker (((smoothDeRham X).d n (n+1)).hom.comp (smoothBidegree X n p).subtype)

/-- The actual de Rham class map on closed forms of a fixed bidegree. -/
def smoothBidegreeClass (X : AnalyticManifold) (n : ℕ) (p : Fin (n+1)) :
    smoothClosedBidegree X n p →ₗ[ℂ] (smoothDeRham X).homology n :=
  (((smoothDeRham X).liftCycles
    (ModuleCat.ofHom ((smoothBidegree X n p).subtype.comp (smoothClosedBidegree X n p).subtype))
    (n+1) ((ComplexShape.up ℕ).next_eq' (by rfl)) (by
      apply ModuleCat.hom_ext
      ext a
      exact a.property) ≫ (smoothDeRham X).homologyπ n)).hom

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
