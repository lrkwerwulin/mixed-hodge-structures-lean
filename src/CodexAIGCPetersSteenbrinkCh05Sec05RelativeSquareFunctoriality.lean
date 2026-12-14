import CodexAIGCPetersSteenbrinkCh05Sec05RelativeSingularCochains
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# Peters–Steenbrink V, Observation 5.49: the specified relative pullback

For a commutative square of continuous maps, the relative pullback is
constructed by applying the genuine shifted mapping-cone functor to
singular cochain pullbacks. Neither a cochain map nor its action on
cohomology is existentially chosen. Identity and composition are proved.
The algebraic and mixed Hodge enhancements are separate modules.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open CategoryTheory Opposite

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05.RelativeSquares

@[simp] theorem singularPullback_id (X : TopCat) :
    singularCochainPullback (𝟙 X) = 𝟙 (singularCochains X) := by
  exact ((CodexAIGC.MixedHodge.ContinuousSingular.continuousCochainFunctor ℚ) ⋙
    ComplexShape.embeddingUpNat.extendFunctor (ModuleCat ℚ)).map_id (op X)

@[simp] theorem singularPullback_comp
    {X Y Z : TopCat} (f : X ⟶ Y) (g : Y ⟶ Z) :
    singularCochainPullback (f ≫ g) =
      singularCochainPullback g ≫ singularCochainPullback f := by
  simp [singularCochainPullback, singularCochainPullbackNat]

/-- A map of topological arrows i→j. The relative cohomology map is
contravariant: H*(j)→H*(i). -/
structure Square {U V U' V' : TopCat} (i : U ⟶ V) (j : U' ⟶ V') where
  left : U ⟶ U'
  right : V ⟶ V'
  comm : left ≫ j = i ≫ right

namespace Square
variable {U V U' V' U'' V'' : TopCat}
  {i : U ⟶ V} {j : U' ⟶ V'} {k : U'' ⟶ V''}

/-- Identity square. -/
def id (i : U ⟶ V) : Square i i where
  left := 𝟙 U
  right := 𝟙 V
  comm := by simp

/-- Compose the actual geometric squares. -/
def comp (S : Square i j) (T : Square j k) : Square i k where
  left := S.left ≫ T.left
  right := S.right ≫ T.right
  comm := by
    rw [Category.assoc, T.comm, ← Category.assoc, S.comm, Category.assoc]

/-- The actual contravariant square of singular cochain maps. -/
theorem cochain_comm (S : Square i j) :
    singularCochainPullback j ≫ singularCochainPullback S.left =
      singularCochainPullback S.right ≫ singularCochainPullback i := by
  rw [← singularPullback_comp, ← singularPullback_comp, S.comm]

/-- The specified map of unshifted cones, with its standard signs. -/
def coneMap (S : Square i j) :
    CochainComplex.mappingCone (singularCochainPullback j) ⟶
      CochainComplex.mappingCone (singularCochainPullback i) :=
  CochainComplex.mappingCone.map
    (singularCochainPullback j) (singularCochainPullback i)
    (singularCochainPullback S.right) (singularCochainPullback S.left)
    S.cochain_comm

/-- Observation 5.49: genuine relative cochain pullback Cone(j*)[-1]→Cone(i*)[-1]. -/
def cochainMap (S : Square i j) :
    relativeSingularCochainComplex j ⟶ relativeSingularCochainComplex i :=
  (CochainComplex.shiftFunctor (ModuleCat ℚ) (-1)).map S.coneMap

/-- Observation 5.49: the exact rational relative cohomology pullback. -/
def bettiMap (S : Square i j) (n : ℤ) :
    relativeSingularCohomology j n ⟶ relativeSingularCohomology i n :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (.up ℤ) n).map S.cochainMap

@[simp] theorem coneMap_id (i : U ⟶ V) :
    (id i).coneMap = 𝟙 _ := by
  simp only [coneMap, id, singularPullback_id]
  exact CochainComplex.mappingCone.map_id (singularCochainPullback i)

@[simp] theorem cochainMap_id (i : U ⟶ V) :
    (id i).cochainMap = 𝟙 _ := by
  unfold cochainMap
  rw [coneMap_id]
  exact (CochainComplex.shiftFunctor (ModuleCat ℚ) (-1)).map_id _

@[simp] theorem bettiMap_id (i : U ⟶ V) (n : ℤ) :
    (id i).bettiMap n = 𝟙 _ := by
  simp [bettiMap]

/-- Contravariant composition of the actual cone maps. -/
theorem coneMap_comp (S : Square i j) (T : Square j k) :
    (S.comp T).coneMap = T.coneMap ≫ S.coneMap := by
  simp only [coneMap, comp, singularPullback_comp]
  exact CochainComplex.mappingCone.map_comp
    (singularCochainPullback k) (singularCochainPullback j)
    (singularCochainPullback i)
    (singularCochainPullback T.right) (singularCochainPullback T.left)
    T.cochain_comm
    (singularCochainPullback S.right) (singularCochainPullback S.left)
    S.cochain_comm

/-- The shifted relative-cochain map is strictly functorial. -/
theorem cochainMap_comp (S : Square i j) (T : Square j k) :
    (S.comp T).cochainMap = T.cochainMap ≫ S.cochainMap := by
  simp only [cochainMap, coneMap_comp, Functor.map_comp]

/-- Functoriality on actual relative cohomology, not abstract carriers. -/
theorem bettiMap_comp (S : Square i j) (T : Square j k) (n : ℤ) :
    (S.comp T).bettiMap n = T.bettiMap n ≫ S.bettiMap n := by
  simp only [bettiMap, cochainMap_comp, Functor.map_comp]

end Square
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05.RelativeSquares
