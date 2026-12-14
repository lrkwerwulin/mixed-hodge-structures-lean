import CodexAIGCPetersSteenbrinkCh05Sec03DiscriminantSquareStatements
import CodexAIGCPetersSteenbrinkCh05Sec05RelativeMHSStatements
import CodexAIGCFieldMixedProducts

/-!
# Peters–Steenbrink V, Theorem 5.35 and Corollary-Definition 5.37
# MHS enhancement of the ACTUAL Mayer–Vietoris complex

The middle Hodge structure is the genuine product
(H_Y^k,W,F) × (H_Z^k,W,F), constructed by the existing
FieldMixedHodgeStructure.prod theorem. It is not a freely
chosen filtration on an unrelated Cartesian product.

Every mixed Hodge morphism has underlying linear map
FIXED by genuine singular cochain pullbacks and the
canonical cone boundary. No formal MHS compatibility proof
is assumed. Canonical Deligne functoriality remains a
separate geometry/filtered-descent proof obligation.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open CategoryTheory Opposite
open CodexAIGC.MixedHodge

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec02
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05

/-- Theorem 5.35 at the full exact-MHS statement level.
One simultaneous choice of Hodge structures on all four
geometric vertices is required in EVERY degree, and the
middle MHS is their prescribed product. -/
structure GeometricAnalyticSquare.MVHodgeExact
    {S : CubicalComplexVariety 2}
    (C : GeometricAnalyticSquare S) where
  longExact : C.MVLongExact
  mixed : ∀ (I : Finset (Fin 2)) (k : ℤ),
    AbsoluteMixed (C.space.obj (op I)) k
  firstMixed : ∀ k : ℤ,
    letI := (mixed (∅ : Finset (Fin 2)) k).finite
    letI := (mixed ({0} : Finset (Fin 2)) k).finite
    letI := (mixed ({1} : Finset (Fin 2)) k).finite
    ∃ f : FieldMixedHodgeMorphism
      (mixed (∅ : Finset (Fin 2)) k).mixed
      ((mixed ({0} : Finset (Fin 2)) k).mixed.prod
        (mixed ({1} : Finset (Fin 2)) k).mixed),
      f.linear = C.mvFirst k
  secondMixed : ∀ k : ℤ,
    letI := (mixed ({0} : Finset (Fin 2)) k).finite
    letI := (mixed ({1} : Finset (Fin 2)) k).finite
    letI := (mixed ({0,1} : Finset (Fin 2)) k).finite
    ∃ f : FieldMixedHodgeMorphism
      ((mixed ({0} : Finset (Fin 2)) k).mixed.prod
        (mixed ({1} : Finset (Fin 2)) k).mixed)
      (mixed ({0,1} : Finset (Fin 2)) k).mixed,
      f.linear = C.mvSecond k
  connectingMixed : ∀ k : ℤ,
    letI := (mixed ({0,1} : Finset (Fin 2)) k).finite
    letI := (mixed (∅ : Finset (Fin 2)) (k+1)).finite
    ∃ f : FieldMixedHodgeMorphism
      (mixed ({0,1} : Finset (Fin 2)) k).mixed
      (mixed (∅ : Finset (Fin 2)) (k+1)).mixed,
      f.linear = longExact.connecting k

/-- Theorem 5.35, MHS version under the sufficient geometric
proper-contractible hypothesis of Proposition 5.13.
This is a pending construction of ONE geometrically induced
Hodge theory with the ACTUAL Mayer–Vietoris arrows. -/
theorem theorem_5_35_mixed_proper_contractible
    {S : CubicalComplexVariety 2}
    (C : GeometricAnalyticSquare S)
    (G : CubicalMayerVietorisRealization C)
    (h : G.IsProperContractible) :
    Nonempty C.MVHodgeExact := by
  sorry

/-- Corollary-Definition 5.37: discriminant squares inherit
the compatible MHS long exact sequence.
This deduction is proof-complete relative to the (still
deferred) geometric descent/MHS existence steps. -/
theorem corollary_definition_5_37_mixed
    {S : CubicalComplexVariety 2}
    (C : GeometricAnalyticSquare S)
    (D : ProperDiscriminantSquare C) :
    Nonempty C.MVHodgeExact := by
  obtain ⟨G,hG⟩ := lemma_definition_5_17_geometric C D
  exact theorem_5_35_mixed_proper_contractible C G hG

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
