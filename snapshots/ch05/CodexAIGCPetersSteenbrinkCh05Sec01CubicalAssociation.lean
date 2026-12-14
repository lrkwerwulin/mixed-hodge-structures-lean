import CodexAIGCPetersSteenbrinkCh05Sec02CubicalGeometry
import CodexAIGCPetersSteenbrinkCh05Sec01CanonicalUnit
import CodexAIGCPetersSteenbrinkCh05Sec01RealizationAugmentation

/-!
# Peters–Steenbrink §5.1.3, Definition 5.10
A k-cubical complex algebraic variety has components X_I
indexed by actual finite subsets I⊆Fin k. The associated
semisimplicial space in degree q is literally
  ⨿_{|I|=q+1} X_I.
Every face is a restriction along an inclusion J⊆I; the
augmented vertex is X_∅. An arbitrary, unrelated simplicial
space therefore cannot be substituted for a cubical variety.

The associated semisimplicial *functorial* construction still requires
an adapter to sorted-face combinatorics; we encode the structural
coherence as a comparison of actual terms/morphisms rather than
assuming an abstract "is hyperresolution" flag.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open CategoryTheory Opposite

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec02
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

variable (k : ℕ)

/-- An algebraically compatible analytic model of an actual cubical scheme:
there are genuine continuous face maps, together with the componentwise
bijections to the SCHEME-theoretic complex points. -/
structure CubicalAnalytification (S : CubicalComplexVariety k) where
  space : (Finset (Fin k))ᵒᵖ ⥤ TopCat
  points : ∀ I : Finset (Fin k),
    space.obj (op I) ≃ ComplexPoint (S.toBase I)
  face_points : ∀ {I J : Finset (Fin k)} (h : I ⊆ J)
    (x : space.obj (op J)),
    ((points I) ((space.map (homOfLE h).op) x)).val =
      ((points J) x).val ≫ S.diagram.map (homOfLE h).op

/-- The degree-q *actual* coproduct of the analytic component spaces
X_I indexed by nonempty cubical faces of cardinality q+1. -/
abbrev CubicalAnalytification.DegreePoints
    {S : CubicalComplexVariety k} (C : CubicalAnalytification k S)
    (q : SemiSimplexCategory) :=
  Σ I : {I : Finset (Fin k) // I.card = q.len+1}, C.space.obj (op I.val)

/-- TopCat equipped with the true coproduct (Sigma) topology. -/
def CubicalAnalytification.degreeSpace
    {S : CubicalComplexVariety k} (C : CubicalAnalytification k S)
    (q : SemiSimplexCategory) : TopCat :=
  TopCat.of (CubicalAnalytification.DegreePoints k C q)

/-- The associated augmented semisimplicial variety, represented by
an actual semisimplicial functor whose objects are genuinely isomorphic
to the above coproducts. All faces must be cubical restrictions.
This is not a free semisimplicial object with arbitrary face maps. -/
structure AssociatedSemiSimplicial
    {S : CubicalComplexVariety k} (C : CubicalAnalytification k S) where
  semi : SemiSimplexCategoryᵒᵖ ⥤ TopCat
  termIso : ∀ q : SemiSimplexCategory,
    semi.obj (op q) ≅ C.degreeSpace k q
  faceRestriction :
    ∀ {n m : SemiSimplexCategory} (f : n ⟶ m)
      (I : {I : Finset (Fin k) // I.card = m.len+1})
      (x : C.space.obj (op I.val)),
      ∃ (J : {J : Finset (Fin k) // J.card = n.len+1})
        (h : J.val ⊆ I.val),
        (termIso n).hom
          ((semi.map f.op) ((termIso m).inv ⟨I,x⟩)) =
          (⟨J, (C.space.map (homOfLE h).op) x⟩ :
            CubicalAnalytification.DegreePoints k C n)
  augmentation : SemiSimplicialAugmentation semi (C.space.obj (op ∅))
  augmentationComponent :
    ∀ n : SemiSimplexCategory
      (I : {I : Finset (Fin k) // I.card = n.len+1})
      (x : C.space.obj (op I.val)),
      augmentation.ε n ((termIso n).inv ⟨I,x⟩) =
        (C.space.map (homOfLE
          (by simp : (∅ : Finset (Fin k)) ⊆ I.val)).op) x

/-- Definition 5.10, cubical cohomological descent: the associated
augmented semisimplicial object has the genuine derived constant-sheaf
comparison η, normalized at its degree-zero Godement augmentation,
and η is a quasi-isomorphism. -/
structure CubicalDescentWitness
    (S : CubicalComplexVariety k)
    (C : CubicalAnalytification k S) where
  associated : AssociatedSemiSimplicial k C
  sheaves : RawAugmentedSemiSheaf ℤ associated.semi
  targetIso : sheaves.Y ≅ C.space.obj (op ∅)
  augmentation_agrees : ∀ n : SemiSimplexCategory,
    sheaves.ε n ≫ targetIso.hom = associated.augmentation.ε n
  actualUnit : GeometricDescentUnit ℤ associated.semi sheaves
  descent : ConstantDescentComparison.IsCohomologicalDescent
    ℤ associated.semi actualUnit.comparison

/-- Definition 5.10: existence of a genuine associated semisimplicial
descent presentation. This is a predicate on actual geometry, not
a declared result for every cubical variety. -/
def CubicalAnalytification.IsCohomologicalDescent
    {S : CubicalComplexVariety k} (C : CubicalAnalytification k S) : Prop :=
  Nonempty (CubicalDescentWitness k S C)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01
