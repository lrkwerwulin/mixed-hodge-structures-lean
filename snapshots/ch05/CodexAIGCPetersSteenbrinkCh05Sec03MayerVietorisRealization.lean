import CodexAIGCPetersSteenbrinkCh05Sec03MayerVietorisMaps
import CodexAIGCPetersSteenbrinkCh05Sec01RealizationAugmentation
import CodexAIGCPetersSteenbrinkCh05Sec01GodementStatements

/-!
# Peters–Steenbrink §5.3.2, Theorem 5.35:
# the actual geometric square-to-semisimplicial realization

A square of algebraic complex varieties is encoded by the genuine
2-cubical scheme S and its analytification C. The corresponding
one-truncated semisimplicial space has:
  degree 0: the DISJOINT UNION of Y and Z;
  degree 1: U;
  degrees >=2: empty.
The two face maps are the ACTUAL pullbacks U→Y and U→Z,
and the augmentation to X is the ACTUAL map.

The ProperContractibleFibers hypothesis below is a sufficient
geometric criterion from Proposition 5.13. The full Theorem 5.35
only needs cohomological descent; a separate fuller statement
must use the canonical Godement sheaf comparison.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open CategoryTheory Opposite
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec02

/-- The actual semisimplicial topological realization of the
cubical square, with face maps prescribed by the geometric
scheme diagram. -/
structure CubicalMayerVietorisRealization
    {S : CubicalComplexVariety 2} (C : GeometricAnalyticSquare S) where
  semi : SemiSimplexCategoryᵒᵖ ⥤ TopCat
  epsilon : SemiSimplicialAugmentation semi (C.space.obj (op ∅))
  degreeZero : (semi.obj (op (SemiSimplexCategory.mk 0))) ≃ₜ
    (C.space.obj (op ({0} : Finset (Fin 2))) ⊕
     C.space.obj (op ({1} : Finset (Fin 2))))
  degreeOne : (semi.obj (op (SemiSimplexCategory.mk 1))) ≃ₜ
    C.space.obj (op ({0,1} : Finset (Fin 2)))
  higherEmpty : ∀ (q : SemiSimplexCategory), 2 ≤ q.len →
    IsEmpty (semi.obj (op q))
  faceLeft : ∀ x : C.space.obj (op ({0,1} : Finset (Fin 2))),
    degreeZero (semi.map (semiFace 0 (0 : Fin 2)).op (degreeOne.symm x)) =
      Sum.inl ((C.space.map
        (homOfLE (by simp : ({0}: Finset (Fin 2)) ⊆ {0,1})).op) x)
  faceRight : ∀ x : C.space.obj (op ({0,1} : Finset (Fin 2))),
    degreeZero (semi.map (semiFace 0 (1 : Fin 2)).op (degreeOne.symm x)) =
      Sum.inr ((C.space.map
        (homOfLE (by simp : ({1}: Finset (Fin 2)) ⊆ {0,1})).op) x)
  augmentLeft : ∀ x : C.space.obj (op ({0} : Finset (Fin 2))),
    epsilon.ε (SemiSimplexCategory.mk 0) (degreeZero.symm (Sum.inl x)) =
      ((C.space.map
        (homOfLE (by simp : (∅ : Finset (Fin 2)) ⊆ {0})).op) x)
  augmentRight : ∀ x : C.space.obj (op ({1} : Finset (Fin 2))),
    epsilon.ε (SemiSimplexCategory.mk 0) (degreeZero.symm (Sum.inr x)) =
      ((C.space.map
        (homOfLE (by simp : (∅ : Finset (Fin 2)) ⊆ {1})).op) x)

/-- This criterion uses the ACTUAL topological realization,
not a formally unrelated contractible space. -/
def CubicalMayerVietorisRealization.IsProperContractible
    {S : CubicalComplexVariety 2} {C : GeometricAnalyticSquare S}
    (G : CubicalMayerVietorisRealization C) : Prop :=
  G.epsilon.ProperContractibleFibers

/-- Theorem 5.35, restricted to squares satisfying the stronger
sufficient proper-contractible-fibres hypothesis of Prop. 5.13:
the canonical signed cohomological Mayer–Vietoris sequence is exact.
The full descent and MHS parts remain separate obligations. -/
theorem theorem_5_35_proper_contractible
    {S : CubicalComplexVariety 2}
    (C : GeometricAnalyticSquare S)
    (G : CubicalMayerVietorisRealization C)
    (h : G.IsProperContractible) :
    Nonempty C.MVLongExact := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
