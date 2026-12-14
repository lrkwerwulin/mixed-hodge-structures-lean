import CodexAIGCPetersSteenbrinkCh05Sec01Realization
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homotopy.Contractible

/-!
Peters–Steenbrink V.2 and Proposition 5.13: geometric augmentation.
The source is the *actual* quotient |X•| of the disjoint union
of the standard simplices; the map to Y will be induced by the
given continuous maps X_n → Y with naturality on every face.
-/
noncomputable section
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01
open CategoryTheory Opposite Simplicial

universe u
variable {X : SemiSimplexCategoryᵒᵖ ⥤ TopCat.{u}} {Y : TopCat.{u}}

/-- A genuine natural augmentation X_• → const(Y): the triangle commutes
for every semisimplicial face injection, not only for adjacent faces. -/
structure SemiSimplicialAugmentation
    (X : SemiSimplexCategoryᵒᵖ ⥤ TopCat.{u}) (Y : TopCat.{u}) where
  ε : ∀ n : SemiSimplexCategory, X.obj (op n) ⟶ Y
  naturality : ∀ {n m : SemiSimplexCategory} (f : n ⟶ m),
    X.map f.op ≫ ε n = ε m

/-- Raw map on the disjoint union of all simplices, constant on
each topological simplex factor. -/
def SemiSimplicialAugmentation.rawMap (A : SemiSimplicialAugmentation X Y) :
    RealizationRawPoints X → Y :=
  fun z => A.ε z.1 z.2.2

/-- Naturality of the geometric augmentation respects the generated
face equivalence relation; this is the key well-definedness proof. -/
theorem SemiSimplicialAugmentation.respects
    (A : SemiSimplicialAugmentation X Y)
    (a b : RealizationRawPoints X)
    (h : (realizationSetoid X).r a b) :
    A.rawMap a = A.rawMap b := by
  induction h with
  | rel a b hab =>
      cases hab with
      | face f t x =>
          change (A.ε _) ((X.map f.op) x) = (A.ε _) x
          have hn := A.naturality f
          exact congrArg (fun g => g x) hn
  | refl a => rfl
  | symm a b hab ih => exact ih.symm
  | trans a b c hab hbc ih₁ ih₂ => exact ih₁.trans ih₂

/-- The genuine quotient-induced geometric augmentation |X_•| → Y. -/
def SemiSimplicialAugmentation.realizationMap (A : SemiSimplicialAugmentation X Y) :
    Realization X → Y :=
  Quotient.lift A.rawMap A.respects

@[simp] theorem SemiSimplicialAugmentation.realizationMap_class
    (A : SemiSimplicialAugmentation X Y) (n : SemiSimplexCategory)
    (t : SimplexCell n) (x : X.obj (op n)) :
    A.realizationMap (realizationClass X n t x) = A.ε n x := rfl

/-- The raw map is continuous for the genuine coproduct/product topology. -/
theorem SemiSimplicialAugmentation.rawMap_continuous
    (A : SemiSimplicialAugmentation X Y) :
    Continuous A.rawMap := by
  apply continuous_sigma
  intro n
  exact (A.ε n).hom.continuous.comp continuous_snd

/-- Continuity of the induced map follows from the actual quotient
topology; this is not an assumed field on an augmentation. -/
theorem SemiSimplicialAugmentation.realizationMap_continuous
    (A : SemiSimplicialAugmentation X Y) :
    Continuous A.realizationMap := by
  exact continuous_quot_lift A.respects A.rawMap_continuous

/-- The continuous map regarded as an actual TopCat morphism. -/
def SemiSimplicialAugmentation.realizationMorphism
    (A : SemiSimplicialAugmentation X Y) :
    TopCat.of (Realization X) ⟶ Y :=
  TopCat.ofHom ⟨A.realizationMap, A.realizationMap_continuous⟩

/-- The exact geometric hypotheses in Proposition 5.13.
A fiber is the actual subtype of |X•| over y, not an unrelated space.
`IsProperMap` includes continuity, compact fibers and closedness. -/
def SemiSimplicialAugmentation.ProperContractibleFibers
    (A : SemiSimplicialAugmentation X Y) : Prop :=
  IsProperMap A.realizationMap ∧
    ∀ y : Y, ContractibleSpace {z : Realization X // A.realizationMap z = y}

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01
