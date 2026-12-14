import CodexAIGCPetersSteenbrinkCh05Sec05RelativeSquareFunctoriality
import CodexAIGCPetersSteenbrinkCh05Sec05RelativeMixedStatements

/-!
# Peters–Steenbrink V, Observation 5.49: algebraic squares and fixed-MHS target

The analytic square is DERIVED from the algebraic square and the
point compatibility already present in AlgebraicAnalyticMap. It is
not an extra hypothesis. This requires injectivity of the given
complex-point equivalences, not any assertion about canonical topology.

The last definition records the exact MHS compatibility goal on
SPECIFIED relative mixed structures. We deliberately do not assert it
for every arbitrary MHS, nor weaken the statement to unrelated
existential Hodge choices. Geometric Deligne realization remains the
outstanding premise needed to establish this goal for the source MHS.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open CategoryTheory
open CodexAIGC.MixedHodge

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

namespace AlgebraicAnalyticMap
variable {X Y Z : ComplexVariety}
  {AX : Analytification X} {AY : Analytification Y} {AZ : Analytification Z}

/-- Equality of the algebraic maps forces equality of their specified
continuous realizations, by compatibility on every complex point. -/
theorem analytic_eq_of_algebraic_eq
    (f g : AlgebraicAnalyticMap X Y AX AY)
    (h : f.algebraic = g.algebraic) : f.analytic = g.analytic := by
  ext x
  apply AY.pointEquiv.injective
  apply Subtype.ext
  rw [f.compatiblePoints, g.compatiblePoints, h]

/-- Identity map of the same algebraic/analytic variety. -/
def identity (X : ComplexVariety) (AX : Analytification X) :
    AlgebraicAnalyticMap X X AX AX where
  algebraic := 𝟙 X.scheme
  over := by simp
  analytic := 𝟙 AX.space
  compatiblePoints := by intro x; simp

/-- Composition keeps the algebraic maps, actual continuous maps,
and pointwise comparison together. -/
def compose (f : AlgebraicAnalyticMap X Y AX AY)
    (g : AlgebraicAnalyticMap Y Z AY AZ) :
    AlgebraicAnalyticMap X Z AX AZ where
  algebraic := f.algebraic ≫ g.algebraic
  over := by rw [Category.assoc, g.over, f.over]
  analytic := f.analytic ≫ g.analytic
  compatiblePoints := by
    intro x
    change (AZ.pointEquiv (g.analytic (f.analytic x))).val = _
    rw [g.compatiblePoints, f.compatiblePoints, Category.assoc]

end AlgebraicAnalyticMap

/-- A commutative square of the book's actual algebraic varieties.
Only scheme commutation is an input; analytic commutation is proved. -/
structure AlgebraicRelativeSquare
    {U V U' V' : ComplexVariety}
    {AU : Analytification U} {AV : Analytification V}
    {AU' : Analytification U'} {AV' : Analytification V'}
    (i : AlgebraicAnalyticMap U V AU AV)
    (j : AlgebraicAnalyticMap U' V' AU' AV') where
  left : AlgebraicAnalyticMap U U' AU AU'
  right : AlgebraicAnalyticMap V V' AV AV'
  comm : left.algebraic ≫ j.algebraic = i.algebraic ≫ right.algebraic

namespace AlgebraicRelativeSquare
variable {U V U' V' : ComplexVariety}
  {AU : Analytification U} {AV : Analytification V}
  {AU' : Analytification U'} {AV' : Analytification V'}
  {i : AlgebraicAnalyticMap U V AU AV}
  {j : AlgebraicAnalyticMap U' V' AU' AV'}

/-- The analytic square follows from the same algebraic square. -/
theorem analytic_comm (S : AlgebraicRelativeSquare i j) :
    S.left.analytic ≫ j.analytic = i.analytic ≫ S.right.analytic := by
  ext x
  apply AV'.pointEquiv.injective
  apply Subtype.ext
  change (AV'.pointEquiv (j.analytic (S.left.analytic x))).val =
    (AV'.pointEquiv (S.right.analytic (i.analytic x))).val
  rw [j.compatiblePoints, S.right.compatiblePoints,
    S.left.compatiblePoints, i.compatiblePoints,
    Category.assoc, Category.assoc, S.comm]

/-- The genuine topological square, with no extra commutation witness. -/
def topological (S : AlgebraicRelativeSquare i j) :
    RelativeSquares.Square i.analytic j.analytic where
  left := S.left.analytic
  right := S.right.analytic
  comm := S.analytic_comm

/-- The prescribed map in Observation 5.49 on actual relative Betti groups. -/
def relativePullback (S : AlgebraicRelativeSquare i j) (n : ℤ) :
    RelativeBetti j n ⟶ RelativeBetti i n :=
  S.topological.bettiMap n

/-- Source-faithful MHS compatibility TARGET on the specified relative
structures: the underlying linear map must equal the canonical pullback.
This is not an unconditional theorem about arbitrary MHS choices. -/
def Observation549MHS (S : AlgebraicRelativeSquare i j) (n : ℤ)
    (Hi : MixedStructureOnRelative i n)
    (Hj : MixedStructureOnRelative j n) : Prop :=
  letI := Hi.finite
  letI := Hj.finite
  ∃ m : FieldMixedHodgeMorphism Hj.mixed Hi.mixed,
    m.linear = (S.relativePullback n).hom

end AlgebraicRelativeSquare
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
