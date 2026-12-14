import CodexAIGCPetersSteenbrinkCh04Foundations
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The actual projective scheme and its affine coordinate charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable MvPolynomial.gradedAlgebra

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

def projectiveScheme (N : ℕ) : AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (N+1)) ℂ)

abbrev ProjectivePoint (N : ℕ) :=
  {L : Submodule ℂ (Fin (N+1) → ℂ) // Module.finrank ℂ L=1}

/-- A concrete analytic realization of the actual Proj scheme.
The coordinate charts are the usual ratios v_j/v_i on one-dimensional lines. -/
structure ProjectiveSpaceModel (N : ℕ) where
  variety : SmoothVariety
  schemeIso : variety.scheme ≅ projectiveScheme N
  dimension : variety.analytic.dimension=N
  lines : variety.analytic.space ≃ ProjectivePoint N
  chart : Fin (N+1) → Chart variety.analytic
  chart_source : ∀ i x, x ∈ (chart i).val.source ↔
    ∃ v ∈ (lines x).val, v i ≠ 0
  chart_coordinates : ∀ i x, x ∈ (chart i).val.source →
    ∀ v ∈ (lines x).val, v i ≠ 0 → ∀ j : Fin N,
      (chart i).val x (Fin.cast dimension.symm j) = v (i.succAbove j) / v i

theorem exists_projectiveSpaceModel (N : ℕ) : Nonempty (ProjectiveSpaceModel N) := by sorry

def standardProjectiveModel (N : ℕ) := Classical.choice (exists_projectiveSpaceModel N)
def standardProjectiveVariety (N : ℕ) := (standardProjectiveModel N).variety

theorem standardProjective_proper (N : ℕ) :
    AlgebraicGeometry.IsProper (standardProjectiveVariety N).toBase := by sorry

theorem standardProjective_compact (N : ℕ) :
    CompactSpace (standardProjectiveVariety N).analytic.space := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
