import CodexAIGCPetersSteenbrinkCh05Sec03EuclideanAnalytification
import CodexAIGCPetersSteenbrinkCh05Sec03SmoothComparison

/-!
# Chapter V: compatibility of the certified singular topology with Chapter IV

A Chapter-IV affine analytic chart already includes the correct evaluation
topology on its polynomial-quotient scheme. Erasing the extra holomorphic
conditions gives a singular Euclidean chart, WITHOUT invoking the new
existence or continuity statements. Quasi-compactness is explicit because
the legacy SmoothVariety stores only locally finite type.

This is a geometric bridge, NOT a proof of the general Deligne-MHS
smooth-agreement clause of Theorem 5.33(iv).
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open CategoryTheory TopologicalSpace
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

/-- Forget only the holomorphic regular-function condition of a smooth
chart; retain its ACTUAL scheme, point map and Euclidean topology. -/
def singularChartOfSmooth (U : SmoothVariety)
    (c : AffineAnalyticChart U.toBase U.analytic U.points) :
    SingularAffineEuclideanChart (smoothAsComplexVariety U)
      (smoothAnalytification U) where
  ambient := c.ambient
  relations := c.relations
  embedding := c.embedding
  openImmersion := c.openImmersion
  over := c.over
  domain := c.domain
  evaluation := c.evaluation
  evaluation_bijective := c.evaluation_bijective
  euclideanTopology := c.euclideanTopology
  point_compatibility := c.point_compatibility

/-- The same finite chart cover, with no new chart or topology chosen. -/
def finiteEuclideanAtlasOfSmooth (U : SmoothVariety) :
    FiniteEuclideanAtlas (smoothAsComplexVariety U) (smoothAnalytification U) := by
  classical
  refine ⟨U.affineCover.image (singularChartOfSmooth U), ?_⟩
  intro x
  obtain ⟨c,hc,hx⟩ := U.affine_covers x
  refine ⟨singularChartOfSmooth U c, Finset.mem_image.mpr ⟨c,hc,rfl⟩, ?_⟩
  exact hx

/-- A Chapter-IV smooth finite-type variety is a certified Chapter-V
Euclidean realization, without changing its analytic space. -/
def euclideanOfSmooth (U : SmoothVariety)
    [AlgebraicGeometry.QuasiCompact U.toBase] :
    EuclideanAnalytification (smoothAsComplexVariety U) where
  analytic := smoothAnalytification U
  quasiCompact := by
    change AlgebraicGeometry.QuasiCompact U.toBase
    infer_instance
  atlas := finiteEuclideanAtlasOfSmooth U

/-- Literal equality of the topology-bearing spaces, not an arbitrary
homeomorphism between different chosen realizations. -/
theorem euclideanOfSmooth_space (U : SmoothVariety)
    [AlgebraicGeometry.QuasiCompact U.toBase] :
    (euclideanOfSmooth U).analytic.space = U.analytic.space := rfl

/-- The original Chapter-IV and certified Chapter-V Betti carriers agree. -/
theorem euclideanOfSmooth_betti (U : SmoothVariety)
    [AlgebraicGeometry.QuasiCompact U.toBase] (k : ℤ) :
    Betti (smoothAsComplexVariety U) (euclideanOfSmooth U).analytic k =
      ordinaryCohomology ℚ U.analytic.space k := rfl

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
