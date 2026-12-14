import CodexAIGCAffineVertexTupleDictionary

/-!  the actual Čech/free alternating-face complex
identifies with the native SSet.chainComplex of genuine vertex tuples.
Its contraction is transported through that constructed chain isomorphism.
The cone retains all old vertices and adds only the chosen vertex a;
no manifold contraction or small-chain QI is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.AffineVertexChains
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
universe u

def vertexNativeChainIso (R : Type u) [Ring R] (E : Type u) :
    AlgebraicTopology.AlternatingFaceMapComplex.obj (vertexModuleAugmented R E).left ≅
      (vertexTuples E).chainComplex (ModuleCat.of R R) :=
  (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} R)).mapIso
    (((SimplicialObject.whiskering (Type u) (ModuleCat.{u} R)).obj
      (vertexFreeFunctor R)).mapIso (vertexTupleNatIso E))

def vertexNativeChainHomotopyEquiv (R : Type u) [Ring R] {E : Type u} (a : E) :
    HomotopyEquiv ((vertexTuples E).chainComplex (ModuleCat.of R R))
      ((ChainComplex.single₀ (ModuleCat.{u} R)).obj (vertexModuleAugmented R E).right) :=
  (HomotopyEquiv.ofIso (vertexNativeChainIso R E).symm).trans
    (vertexChainHomotopyEquiv R a)

def tupleCone {E : Type u} (a : E) (n : ℕ) (v : Fin (n+1) → E) : Fin (n+2) → E :=
  (vertexCoordinates E (n+1)).hom
    ((vertexExtraDegeneracy a).s n ((vertexCoordinates E n).inv v))

@[simp] lemma tupleCone_zero {E : Type u} (a : E) (n : ℕ) (v : Fin (n+1) → E) :
    tupleCone a n v 0 = a :=
  vertexCoordinates_extra_zero a n _

@[simp] lemma tupleCone_succ {E : Type u} (a : E) (n : ℕ) (v : Fin (n+1) → E)
    (i : Fin (n+1)) : tupleCone a n v i.succ = v i := by
  rw [tupleCone, vertexCoordinates_extra_succ]
  exact congrFun (ConcreteCategory.congr_hom (vertexCoordinates E n).inv_hom_id v) i

lemma tupleCone_range {E : Type u} (a : E) (n : ℕ) (v : Fin (n+1) → E) :
    Set.range (tupleCone a n v) = insert a (Set.range v) := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp only [tupleCone_succ]; exact Set.mem_insert_of_mem _ (Set.mem_range_self i)
  · rintro (hy | ⟨i, rfl⟩)
    · exact ⟨0, (tupleCone_zero a n v).trans hy.symm⟩
    · exact ⟨i.succ, tupleCone_succ a n v i⟩

lemma tupleCone_vertices_mem {E : Type u} {A : Set E} {a : E} (ha : a ∈ A)
    (n : ℕ) (v : Fin (n+1) → E) (hv : ∀ i, v i ∈ A) :
    ∀ i, tupleCone a n v i ∈ A := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using ha
  | succ i => simpa using hv i
end CodexAIGC.MixedHodge.AffineVertexChains
