/-
Gelfand--Manin I.7.3, I.7.9--11 and the constant-coefficient part of I.4.
These statements intentionally reuse mathlib's proved constructions; the
book's explicit alternating-sign boundary is identified on each generator.
-/
module
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
@[expose] public section
set_option autoImplicit false
universe u v w
open CategoryTheory Limits Opposite
open scoped Simplicial
namespace GM.ChapterI
noncomputable section

section Alternating
variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- I.7.3: the differential is the actual alternating sum of face maps. -/
def simplicialBoundary (X : SimplicialObject C) (n : ℕ) :
    X.obj (op ⦋n + 1⦌) ⟶ X.obj (op ⦋n⦌) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • X.δ i

theorem simplicialBoundary_squared (X : SimplicialObject C) (n : ℕ) :
    simplicialBoundary X (n + 1) ≫ simplicialBoundary X n = 0 :=
  AlgebraicTopology.AlternatingFaceMapComplex.d_squared X n

/-- I.7.3 dual: the cochain differential is the alternating sum of cofaces. -/
def cosimplicialBoundary (X : CosimplicialObject C) (n : ℕ) :
    X.obj ⦋n⦌ ⟶ X.obj ⦋n + 1⦌ :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • X.δ i

theorem cosimplicialBoundary_squared (X : CosimplicialObject C) (n : ℕ) :
    cosimplicialBoundary X n ≫ cosimplicialBoundary X (n + 1) = 0 :=
  AlgebraicTopology.AlternatingCofaceMapComplex.d_squared X n

/-- The chain complex, not merely an asserted square-zero equation. -/
def simplicialChainComplex (X : SimplicialObject C) : ChainComplex C ℕ :=
  ChainComplex.of (fun n => X.obj (op ⦋n⦌)) (simplicialBoundary X)
    (simplicialBoundary_squared X)

/-- The dual cochain complex. -/
def cosimplicialCochainComplex (X : CosimplicialObject C) : CochainComplex C ℕ :=
  CochainComplex.of (fun n => X.obj ⦋n⦌) (cosimplicialBoundary X)
    (cosimplicialBoundary_squared X)

variable [HasCoproducts.{w} C]

/-- I.4.1--2, constant coefficients: the chain object is the coproduct of
copies of A indexed by simplices; its boundary has the book's signed formula. -/
theorem boundary_on_simplex (X : SSet.{w}) (A : C) {n : ℕ}
    (x : X.obj (op ⦋n + 1⦌)) :
    X.ιChainComplex x ≫ (X.chainComplex A).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • X.ιChainComplex (X.δ i x) :=
  X.ιChainComplex_d A x

/-- Constant-coefficient chains satisfy the chain-complex identity. -/
theorem simplicial_chains_squared (X : SSet.{w}) (A : C) (n : ℕ) :
    (X.chainComplex A).d (n + 2) (n + 1) ≫ (X.chainComplex A).d (n + 1) n = 0 :=
  (X.chainComplex A).d_comp_d _ _ _

/-- I.2.15/I.4 functoriality: a map sends a simplex generator to its image. -/
theorem chains_map_on_simplex {X Y : SSet.{w}} (f : X ⟶ Y) (A : C)
    {n : ℕ} (x : X.obj (op ⦋n⦌)) :
    X.ιChainComplex x ≫ (SSet.chainComplexMap f A).f n =
      Y.ιChainComplex (f.app _ x) :=
  SSet.ι_chainComplexMap_f X Y f A x

/-- A simplicial homotopy induces a genuine chain homotopy. -/
def simplicial_homotopy_chain_homotopy {X Y : SSet.{w}} {f g : X ⟶ Y}
    (H : SSet.Homotopy f g) (A : C) :
    Homotopy (SSet.chainComplexMap f A) (SSet.chainComplexMap g A) :=
  H.chainComplexMap A

end Alternating

section Homotopy
variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι}
  {K L : HomologicalComplex C c} {f g : K ⟶ L}

/-- I.7.10: chain-homotopic maps induce exactly the same homology map. -/
theorem homotopy_induces_equal_homology (H : Homotopy f g) (i : ι)
    [K.HasHomology i] [L.HasHomology i] :
    HomologicalComplex.homologyMap f i = HomologicalComplex.homologyMap g i :=
  H.homologyMap_eq i

/-- I.7.10: a chain-homotopy equivalence induces an isomorphism on homology. -/
def homotopyEquivalenceHomologyIso (H : HomotopyEquiv K L) (i : ι)
    [K.HasHomology i] [L.HasHomology i] : K.homology i ≅ L.homology i :=
  H.toHomologyIso i
end Homotopy

section SingularHomotopy
variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasCoproducts.{w} C] [CategoryWithHomology C]
  {X Y : TopCat.{w}} {f g : X ⟶ Y}

/-- I.7.11, singular case: a continuous homotopy gives equal maps in actual
singular homology, with arbitrary constant coefficients in C. -/
theorem singular_homotopy_invariance (H : TopCat.Homotopy f g) (A : C) (n : ℕ) :
    HomologicalComplex.homologyMap
      (((AlgebraicTopology.singularChainComplexFunctor C).obj A).map f) n =
    HomologicalComplex.homologyMap
      (((AlgebraicTopology.singularChainComplexFunctor C).obj A).map g) n :=
  H.congr_homologyMap_singularChainComplexFunctor A n

end SingularHomotopy
end
end GM.ChapterI
