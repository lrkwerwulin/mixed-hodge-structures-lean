import CodexAIGCAffineVertexCechContraction

/-!  native Čech-nerve points are actual ordered
vertex tuples, naturally under every simplex map. The dictionary is
constructed by genuine wide-pullback projections and their universal lift,
not assumed as an isomorphism or encoded by relabeling bases. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.AffineVertexChains
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
universe u

def vertexTuples (E : Type u) : SSet.{u} where
  obj n := Fin (n.unop.len + 1) → E
  map φ := ↾fun v i => v (φ.unop.toOrderHom i)
  map_id n := by ext v i; rfl
  map_comp φ ψ := by ext v i; rfl

def vertexCoordinates (E : Type u) (n : ℕ) :
    (vertexAugmented E).left _⦋n⦌ ≅ (Fin (n+1) → E) where
  hom := ↾fun x i => (WidePullback.π (fun _ : Fin (n+1) => (vertexArrow E).hom) i) x
  inv := WidePullback.lift
    (↾fun _ : Fin (n+1) → E => (PUnit.unit : PUnit.{u+1}))
    (fun i => ↾fun v : Fin (n+1) → E => v i) (by intro i; ext v; rfl)
  hom_inv_id := by
    apply WidePullback.hom_ext
    · intro i
      rw [Category.assoc, WidePullback.lift_π]
      rfl
    · ext x
      subsingleton
  inv_hom_id := by
    ext v i
    exact ConcreteCategory.congr_hom (WidePullback.lift_π
      (fun _ : Fin (n+1) => (vertexArrow E).hom)
      (↾fun _ : Fin (n+1) → E => (PUnit.unit : PUnit.{u+1}))
      (fun i => ↾fun v : Fin (n+1) → E => v i)
      (by intro i; ext v; rfl) i) v

def vertexTupleNatIso (E : Type u) : (vertexAugmented E).left ≅ vertexTuples E :=
  NatIso.ofComponents (fun n => vertexCoordinates E n.unop.len) (by
    intro n m φ
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    change ((Arrow.cechNerve (vertexArrow E)).map φ ≫
      WidePullback.π (fun _ : Fin (m.unop.len+1) => (vertexArrow E).hom) i) x =
      (WidePullback.π (fun _ : Fin (n.unop.len+1) => (vertexArrow E).hom)
        (φ.unop.toOrderHom i)) x
    rw [Arrow.cechNerve_map, WidePullback.lift_π]; rfl)

lemma vertexCoordinates_extra_zero {E : Type u} (a : E) (n : ℕ)
    (x : (vertexAugmented E).left _⦋n⦌) :
    (vertexCoordinates E (n+1)).hom ((vertexExtraDegeneracy a).s n x) 0 = a := by
  exact ConcreteCategory.congr_hom (vertexExtraDegeneracy_first a n) x

lemma vertexCoordinates_extra_succ {E : Type u} (a : E) (n : ℕ)
    (x : (vertexAugmented E).left _⦋n⦌) (i : Fin (n+1)) :
    (vertexCoordinates E (n+1)).hom ((vertexExtraDegeneracy a).s n x) i.succ =
      (vertexCoordinates E n).hom x i := by
  exact ConcreteCategory.congr_hom (vertexExtraDegeneracy_succ a n i) x

lemma vertexCoordinates_extra_range {E : Type u} (a : E) (n : ℕ)
    (x : (vertexAugmented E).left _⦋n⦌) :
    Set.range ((vertexCoordinates E (n+1)).hom ((vertexExtraDegeneracy a).s n x)) =
      insert a (Set.range ((vertexCoordinates E n).hom x)) := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => simp [vertexCoordinates_extra_zero]
    | succ i =>
      rw [vertexCoordinates_extra_succ]
      exact Set.mem_insert_of_mem _ (Set.mem_range_self i)
  · rintro (hy | ⟨i, rfl⟩)
    · exact ⟨0, (vertexCoordinates_extra_zero a n x).trans hy.symm⟩
    · exact ⟨i.succ, vertexCoordinates_extra_succ a n x i⟩
end CodexAIGC.MixedHodge.AffineVertexChains

