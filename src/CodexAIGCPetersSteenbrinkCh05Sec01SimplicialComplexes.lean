import CodexAIGCPetersSteenbrinkCh05Sec01Foundations
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
Peters–Steenbrink, Chapter 5 §5.1.1, equation (V–1), pp.110–111.

The alternating face-map CHAIN complex is **the actual proved mathlib
functor** `AlgebraicTopology.alternatingFaceMapComplex`; its d²=0 is
already proved, and no sorry or new formal differential object is needed.

For a cosimplicial object the cochain arrow is the actual finite
alternating sum of the covariant face maps.
-/

noncomputable section
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01
open CategoryTheory Simplicial
open AlgebraicTopology
universe u v

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- The book's normalized-unrestricted chain complex from a simplicial
object. Terms are the genuine simplices X_n and d=∑(-1)^i d_i. -/
def simplicialAlternatingChain (X : SimplicialObj C) :
    ChainComplex C ℕ :=
  (alternatingFaceMapComplex C).obj X

/-- This is the original X_n in homological degree n. -/
theorem simplicialAlternatingChain_degree
    (X : SimplicialObj C) (n : ℕ) :
    (simplicialAlternatingChain C X).X n =
      X.obj (Opposite.op (SimplexCategory.mk n)) :=
  rfl

/-- The actual differential is mathlib's alternating face-map sum. -/
theorem simplicialAlternatingChain_differential
    (X : SimplicialObj C) (n : ℕ) :
    (simplicialAlternatingChain C X).d (n+1) n =
      AlternatingFaceMapComplex.objD X n := by
  simpa only [simplicialAlternatingChain] using
    (AlgebraicTopology.alternatingFaceMapComplex_obj_d X n)

/-- The book's alternating coface map in a cosimplicial object. -/
def cosimplicialAlternatingD (X : CosimplicialObj C) (n : ℕ) :
    X.obj (SimplexCategory.mk n) ⟶ X.obj (SimplexCategory.mk (n+1)) :=
  ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • X.map (SimplexCategory.δ i)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01
