import CodexAIGCPetersSteenbrinkCh05Sec02CubicalGeometry
import CodexAIGCPetersSteenbrinkCh05Sec05RelativeSingularCochains
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Peters–Steenbrink V §5.3.2, Theorem 5.35: actual MV arrows

The 2-cubical diagram of complex schemes is not an arbitrary square
of unrelated topological spaces. It has a single functor of C-schemes
and a compatible functor of analytic spaces; every face on complex
points equals the algebraic scheme face map.

We DEFINE the maps in the source Mayer–Vietoris sequence as genuine
singular-cochain pullbacks:
  H^k(X) -> H^k(Y) x H^k(Z) -> H^k(U).
The second arrow has the correct sign f_Y^* - f_Z^*.
The connecting homomorphism, exactness, cohomological descent,
and compatibility with canonical Deligne MHS are separate obligations.
This module does not assume that an arbitrary square has exact MV.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec02
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05

/-- An analytified genuine 2-cubical C-variety. Exact compatibility
with scheme maps on C-points prevents arbitrary unrelated squares. -/
structure GeometricAnalyticSquare (S : CubicalComplexVariety 2) where
  space : (Finset (Fin 2))ᵒᵖ ⥤ TopCat
  points : ∀ I : Finset (Fin 2),
    space.obj (op I) ≃
      CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.ComplexPoint (S.toBase I)
  facePoints : ∀ {I J : Finset (Fin 2)} (h : I ⊆ J)
    (x : space.obj (op J)),
    ((points I) ((space.map (homOfLE h).op) x)).val =
      ((points J) x).val ≫ S.diagram.map (homOfLE h).op

private def rootI : Finset (Fin 2) := ∅
private def leftI : Finset (Fin 2) := {0}
private def rightI : Finset (Fin 2) := {1}
private def overlapI : Finset (Fin 2) := {0,1}

private theorem root_left : rootI ⊆ leftI := by
  simp [rootI,leftI]
private theorem root_right : rootI ⊆ rightI := by
  simp [rootI,rightI]
private theorem left_overlap : leftI ⊆ overlapI := by
  simp [leftI,overlapI]
private theorem right_overlap : rightI ⊆ overlapI := by
  simp [rightI,overlapI]

/-- Genuine rational singular Betti cohomology of a particular vertex. -/
abbrev GeometricAnalyticSquare.vertexBetti
    {S : CubicalComplexVariety 2} (C : GeometricAnalyticSquare S)
    (I : Finset (Fin 2)) (k : ℤ) : ModuleCat ℚ :=
  (singularCochains (C.space.obj (op I))).homology k

/-- The map H^k(X_I) -> H^k(X_J) for I subset J
is induced by the ACTUAL continuous face map. -/
def GeometricAnalyticSquare.facePullback
    {S : CubicalComplexVariety 2} (C : GeometricAnalyticSquare S)
    {I J : Finset (Fin 2)} (h : I ⊆ J) (k : ℤ) :
    C.vertexBetti I k ⟶ C.vertexBetti J k :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (.up ℤ) k).map
    (singularCochainPullback (C.space.map (homOfLE h).op))

/-- The actual first Mayer–Vietoris map (pullbacks to the two faces). -/
def GeometricAnalyticSquare.mvFirst
    {S : CubicalComplexVariety 2} (C : GeometricAnalyticSquare S)
    (k : ℤ) :
    (C.vertexBetti rootI k) →ₗ[ℚ]
      (C.vertexBetti leftI k × C.vertexBetti rightI k) :=
  (C.facePullback root_left k).hom.prod
    (C.facePullback root_right k).hom

/-- The actual second Mayer–Vietoris map, with its sign:
(a,b) ↦ a|_(overlap) − b|_(overlap). -/
def GeometricAnalyticSquare.mvSecond
    {S : CubicalComplexVariety 2} (C : GeometricAnalyticSquare S)
    (k : ℤ) :
    (C.vertexBetti leftI k × C.vertexBetti rightI k) →ₗ[ℚ]
      C.vertexBetti overlapI k :=
  ((C.facePullback left_overlap k).hom).comp
    (LinearMap.fst ℚ (C.vertexBetti leftI k) (C.vertexBetti rightI k)) -
  ((C.facePullback right_overlap k).hom).comp
    (LinearMap.snd ℚ (C.vertexBetti leftI k) (C.vertexBetti rightI k))

/-- The source's sequence, with its genuine first and second
maps, is described by this NONTRIVIAL exactness target.
Existence is NOT postulated for arbitrary cubical squares:
the user of this structure must supply a proof of descent. -/
structure GeometricAnalyticSquare.MVLongExact
    {S : CubicalComplexVariety 2} (C : GeometricAnalyticSquare S) where
  connecting : ∀ k : ℤ,
    C.vertexBetti overlapI k →ₗ[ℚ] C.vertexBetti rootI (k+1)
  exactMiddle : ∀ k : ℤ,
    Function.Exact (C.mvFirst k) (C.mvSecond k)
  exactOverlap : ∀ k : ℤ,
    Function.Exact (C.mvSecond k) (connecting k)
  exactRoot : ∀ k : ℤ,
    Function.Exact (connecting k) (C.mvFirst (k+1))

/-- The two cohomological pullback paths from the root to the
intersection agree. This is functoriality of actual singular
cohomology applied to the commutative cubical square. -/
theorem GeometricAnalyticSquare.pullback_square_commutes
    {S : CubicalComplexVariety 2} (C : GeometricAnalyticSquare S)
    (k : ℤ) :
    (C.facePullback root_left k) ≫ (C.facePullback left_overlap k) =
      (C.facePullback root_right k) ≫
        (C.facePullback right_overlap k) := by
  simp only [GeometricAnalyticSquare.facePullback, ← Functor.map_comp]
  congr 1
  dsimp [singularCochainPullback, singularCochainPullbackNat]
  simp only [← Functor.map_comp]
  congr 1
  rw [← op_comp, ← op_comp]
  simp only [← Functor.map_comp]
  congr 1

/-- Consequently the source's first two actual MV maps compose
to zero, independently of descent or a mixed Hodge structure. -/
theorem GeometricAnalyticSquare.mv_second_comp_first_zero
    {S : CubicalComplexVariety 2} (C : GeometricAnalyticSquare S)
    (k : ℤ) :
    (C.mvSecond k).comp (C.mvFirst k) = 0 := by
  ext x
  have h := congrArg (fun f : C.vertexBetti rootI k ⟶
      C.vertexBetti overlapI k => f.hom x)
      (C.pullback_square_commutes k)
  simp only [GeometricAnalyticSquare.mvFirst,
    GeometricAnalyticSquare.mvSecond, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.prod_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.zero_apply,
    Function.prod]
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
    sub_eq_zero.mpr h

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
