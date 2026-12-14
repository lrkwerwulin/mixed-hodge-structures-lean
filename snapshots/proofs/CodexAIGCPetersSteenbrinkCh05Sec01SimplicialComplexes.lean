import CodexAIGCPetersSteenbrinkCh05Sec01Foundations
import GM.ChapterI.ChainComplexes
import GM.ChapterI.Realization

/-!
Peters–Steenbrink, Chapter 5 §5.1.1, equation (V–1), pp.110–111.

The simplicial and cosimplicial complexes use the existing
Gelfand–Manin I.7.3 constructions. The simplicial realization uses
Gelfand–Manin I.3.2.
-/

noncomputable section
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01
open CategoryTheory Simplicial
open AlgebraicTopology
universe u v

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- The book's unnormalized chain complex from a simplicial
object. Terms are the genuine simplices X_n and d=∑(-1)^i d_i. -/
def simplicialAlternatingChain (X : SimplicialObj C) :
    ChainComplex C ℕ :=
  GM.ChapterI.simplicialChainComplex X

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
  simp only [simplicialAlternatingChain, GM.ChapterI.simplicialChainComplex,
    ChainComplex.of_d, GM.ChapterI.simplicialBoundary, AlternatingFaceMapComplex.objD]

/-- The book's alternating coface map in a cosimplicial object. -/
def cosimplicialAlternatingD (X : CosimplicialObj C) (n : ℕ) :
    X.obj (SimplexCategory.mk n) ⟶ X.obj (SimplexCategory.mk (n+1)) :=
  GM.ChapterI.cosimplicialBoundary X n

/-- Equation (V–1) for cosimplicial objects. -/
def cosimplicialAlternatingCochain (X : CosimplicialObj C) : CochainComplex C ℕ :=
  GM.ChapterI.cosimplicialCochainComplex X

theorem cosimplicialAlternatingCochain_degree (X : CosimplicialObj C) (n : ℕ) :
    (cosimplicialAlternatingCochain C X).X n = X.obj (SimplexCategory.mk n) :=
  rfl

theorem cosimplicialAlternatingCochain_differential (X : CosimplicialObj C) (n : ℕ) :
    (cosimplicialAlternatingCochain C X).d n (n+1) = cosimplicialAlternatingD C X n := by
  simp only [cosimplicialAlternatingCochain, GM.ChapterI.cosimplicialCochainComplex,
    CochainComplex.of_d, cosimplicialAlternatingD]

theorem cosimplicialAlternatingD_squared (X : CosimplicialObj C) (n : ℕ) :
    cosimplicialAlternatingD C X n ≫ cosimplicialAlternatingD C X (n+1) = 0 :=
  GM.ChapterI.cosimplicialBoundary_squared X n

/-- The cubical truncation in Definition 5.1 uses the full subcategory
on the finite initial segments `[k]` with `k < n`. -/
abbrev TruncatedCubeIndex (n : ℕ) :=
  ObjectProperty.FullSubcategory (C := CubeIndex ℕ)
    (fun I => ∃ k : ℕ, k < n ∧ I = Finset.range (k + 1))

/-- The simplicial realization in 5.1 uses all order maps in the
generating relation of the quotient. -/
abbrev simplicialSpaceRealization (X : SimplicialObj TopCat.{u}) :=
  GM.ChapterI.Realization X

/-- The level map of (V–2) sends `x` to the class of the simplex barycenter and `x`. -/
def simplicialSpaceRealizationBarycenter (X : SimplicialObj TopCat.{u}) (n : SimplexCategory) :
    X.obj (Opposite.op n) ⟶ TopCat.of (simplicialSpaceRealization X) :=
  TopCat.ofHom ⟨
    fun x => GM.ChapterI.Realization.cellMap X n (⟨stdSimplex.barycenter⟩, x),
    (GM.ChapterI.Realization.cellMap X n).continuous.comp
      (continuous_const.prodMk continuous_id)⟩

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01
