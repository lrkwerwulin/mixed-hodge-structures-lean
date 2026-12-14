import CodexAIGCPetersSteenbrinkCh02StrongHodge
import Mathlib.GroupTheory.Perm.Sign

/-! The harmonic representatives in Proposition 2.22. The Hodge star is
specified pointwise by the metric ω(v,Jw) and the orientation of ω^dim X. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory Ch04 AnalyticRealAtlas ManifoldDifferentialForms

local instance (X : AnalyticManifold) : ChartedSpace (Coordinates X) X.space := atlasChartedSpace X
local instance (X : AnalyticManifold) : IsManifold (𝓘(ℝ, Coordinates X)) ∞ X.space := atlasRealManifold X

private def orientedVolumeNumerator (X : AnalyticManifold)
    (form : Coordinates X [⋀^Fin 2]→L[ℝ] ℝ) {k l : ℕ} (h : k+l=2*X.dimension)
    (v : Fin k ⊕ Fin l → Coordinates X) : ℝ :=
  let w (i : Fin (2*X.dimension)) := v (finSumFinEquiv.symm (Fin.cast h.symm i))
  ∑ σ : Equiv.Perm (Fin (2*X.dimension)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∏ a : Fin X.dimension,
      form ![w (σ ⟨2*a.val, by omega⟩), w (σ ⟨2*a.val+1, by omega⟩)]

/-- Characterization of the star by evaluation on positively oriented
orthonormal frames, in the genuine tangent coordinates of the atlas. -/
def IsKahlerHodgeStar (X : AnalyticManifold) (K : KahlerForm X) (k l : ℕ)
    (h : k+l=2*X.dimension) (S : (smoothDeRham X).X k →ₗ[ℂ] (smoothDeRham X).X l) : Prop :=
  ∀ (x : X.space) (v : Fin k ⊕ Fin l → Coordinates X),
    let e := selectedAtlasChart X x
    let form := K.form e (e.val x)
    (∀ i j, form ![v i, Complex.I • v j] = if i=j then 1 else 0) →
    0 < orientedVolumeNumerator X form h v →
    ∀ a : (smoothDeRham X).X k,
      let α : SmoothComplexForm (M := X.space) (𝓘(ℝ, Coordinates X)) k := a
      let β : SmoothComplexForm (M := X.space) (𝓘(ℝ, Coordinates X)) l := S a
      β x (v ∘ Sum.inr) = α x (v ∘ Sum.inl)

theorem exists_kahlerHodgeStar (X : AnalyticManifold) (K : KahlerForm X) (k l : ℕ)
    (h : k+l=2*X.dimension) :
    ∃ S : (smoothDeRham X).X k →ₗ[ℂ] (smoothDeRham X).X l, IsKahlerHodgeStar X K k l h S := by
  sorry

def kahlerHodgeStar (X : AnalyticManifold) (K : KahlerForm X) (k l : ℕ)
    (h : k+l=2*X.dimension) := Classical.choose (exists_kahlerHodgeStar X K k l h)

/-- A harmonic form on a compact Kähler manifold is closed and co-closed.
Co-closedness is expressed by d(*α)=0 using the metric star. -/
def IsKahlerHarmonic (X : AnalyticManifold) (K : KahlerForm X) (k : ℕ)
    (hk : k ≤ 2*X.dimension) (a : (smoothDeRham X).X k) : Prop :=
  let l := 2*X.dimension-k
  ((smoothDeRham X).d k (k+1)).hom a = 0 ∧
    ((smoothDeRham X).d l (l+1)).hom (kahlerHodgeStar X K k l (by omega) a) = 0

/-- The harmonic-representative clause of Proposition 2.22. -/
theorem proposition_2_22_harmonic (X : AnalyticManifold) [CompactSpace X.space]
    (K : KahlerForm X) (k : ℕ) (hk : k ≤ 2*X.dimension) (p : Fin (k+1))
    (y : Ch04.hypercohomology ℂ X.space (holomorphicDeRhamPlus X) k) :
    y ∈ componentInTotalDegree X k p ↔
      ∃ a : smoothClosedBidegree X k p, IsKahlerHarmonic X K k hk a.val.val ∧
        smoothHolomorphicComparison X k (smoothBidegreeClass X k p a) = y := by
  sorry

/-- The actual filtration is the sum of the harmonic Hodge components. -/
theorem proposition_2_22_harmonicFiltration (X : AnalyticManifold) [CompactSpace X.space]
    (K : KahlerForm X) (k : ℕ) (hk : k ≤ 2*X.dimension) (p : ℤ) :
    (putativeHodgeFiltration X k).step p =
      ⨆ i : {i : Fin (k+1) // p ≤ ((i : Fin (k+1)).val : ℤ)}, componentInTotalDegree X k i.val := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
