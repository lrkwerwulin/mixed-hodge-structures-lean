import CodexAIGCPetersSteenbrinkCh05Sec05CompactSupport
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Peters–Steenbrink, Chapter V, Proposition 5.53

The old statement of Proposition 5.53 only asserted the existence of
an abstract linear equivalence between two actual relative-cohomology
carriers H*(X,T) and H*(Y,E). That is too weak: the source asserts that
the *specified canonical proper-pullback map* is an isomorphism of MHS.

This file constructs that specific arrow at the genuine mapping-cone
cochain level. Both the algebraic and analytic squares must commute.
The linear comparison is obtained by applying the actual homology
functor to the shifted mapping-cone map.

The isomorphism and MHS properties are still proof obligations;
no arbitrary quasi-isomorphism is chosen.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open CategoryTheory
open CodexAIGC.MixedHodge
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05

/-- Record the two commuting continuous squares. Point compatibility
with the algebraic maps already proves these equalities in
CanonicalModificationMHS; they do not certify the Euclidean topology. -/
structure ProperModificationAnalyticSquare
    {U : CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.ComplexVariety}
    {AU : CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.Analytification U}
    {C D : AlgebraicCompactification U AU}
    (f : ProperCompactificationModification C D) where
  analyticBoundaryComm :
    f.boundaryMap.analytic ≫ C.boundaryInclusion.analytic =
      D.boundaryInclusion.analytic ≫ f.modification.analytic
  analyticOpenComm :
    D.openInclusion.analytic ≫ f.modification.analytic =
      C.openInclusion.analytic

/-- Original pair H*(X,T): the actual pullback cochain map
C*(X)→C*(T). -/
private def oldPairCochainMap
    {U : CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.ComplexVariety}
    {AU : CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.Analytification U}
    (C : AlgebraicCompactification U AU) :
    singularCochains C.ambientAn.space ⟶
      singularCochains C.boundaryAn.space :=
  singularCochainPullback C.boundaryInclusion.analytic

/-- New pair H*(Y,E). -/
private def newPairCochainMap
    {U : CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.ComplexVariety}
    {AU : CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.Analytification U}
    (D : AlgebraicCompactification U AU) :
    singularCochains D.ambientAn.space ⟶
      singularCochains D.boundaryAn.space :=
  singularCochainPullback D.boundaryInclusion.analytic

/-- The square of actual *contravariant singular cochain pullbacks*
commutes, by the geometric compatibility on analytic points. -/
theorem properModificationCochainSquare
    {U : CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.ComplexVariety}
    {AU : CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.Analytification U}
    {C D : AlgebraicCompactification U AU}
    (f : ProperCompactificationModification C D)
    (h : ProperModificationAnalyticSquare f) :
    oldPairCochainMap C ≫
      singularCochainPullback f.boundaryMap.analytic =
      singularCochainPullback f.modification.analytic ≫
        newPairCochainMap D := by
  simp only [oldPairCochainMap, newPairCochainMap,
    singularCochainPullback, singularCochainPullbackNat,
    ← Functor.map_comp]
  simpa only [← op_comp] using
    congrArg (fun g =>
      (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat ℚ)).map
        ((CodexAIGC.MixedHodge.ContinuousSingular.continuousCochainFunctor ℚ).map g.op))
      h.analyticBoundaryComm

/-- The EXACT morphism on the shifted mapping cone representing
f*: H*(X,T)→H*(Y,E). -/
def properModificationRelativeCochainMap
    {U : CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.ComplexVariety}
    {AU : CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.Analytification U}
    {C D : AlgebraicCompactification U AU}
    (f : ProperCompactificationModification C D)
    (h : ProperModificationAnalyticSquare f) :
    relativeSingularCochainComplex C.boundaryInclusion.analytic ⟶
      relativeSingularCochainComplex D.boundaryInclusion.analytic :=
  (CochainComplex.shiftFunctor (ModuleCat ℚ) (-1)).map
    (CochainComplex.mappingCone.map
      (oldPairCochainMap C)
      (newPairCochainMap D)
      (singularCochainPullback f.modification.analytic)
      (singularCochainPullback f.boundaryMap.analytic)
      (properModificationCochainSquare f h))

/-- Proposition 5.53's ACTUAL natural pullback in degree k. -/
def properModificationRelativeBettiMap
    {U : CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.ComplexVariety}
    {AU : CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.Analytification U}
    {C D : AlgebraicCompactification U AU}
    (f : ProperCompactificationModification C D)
    (h : ProperModificationAnalyticSquare f) (k : ℤ) :
    compactSupportBetti C k ⟶ compactSupportBetti D k :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (.up ℤ) k).map
    (properModificationRelativeCochainMap f h)

/-- Isomorphism target for the SPECIFIED map. This records a proposition,
not a theorem for arbitrary analytic topologies. Certified Euclidean
geometry is required by the actual Proposition 5.53 statement in
EuclideanCompactificationNaturality. -/
def Proposition553CanonicalMapIsIsoGoal
    {U : CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.ComplexVariety}
    {AU : CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.Analytification U}
    {C D : AlgebraicCompactification U AU}
    (f : ProperCompactificationModification C D)
    (h : ProperModificationAnalyticSquare f) (k : ℤ) : Prop :=
  IsIso (properModificationRelativeBettiMap f h k)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
