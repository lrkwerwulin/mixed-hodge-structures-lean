import CodexAIGCPetersSteenbrinkCh05Sec01Foundations
import Mathlib.CategoryTheory.Functor.Const
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Sets.Opens

/-!
# The open cover nerve (Example 5.2(2))

An increasing list of indices labels the intersection of its open sets.
The simplex space is the topological coproduct of these intersections.
Restriction along an order embedding selects a sublist and keeps the point.
-/

open CategoryTheory Opposite TopologicalSpace

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01

universe u

variable {X : TopCat.{u}} {A : Type u} [LinearOrder A] (U : A → Opens X)

/-- The simplex space in degree `n`, with each finite set of indices in increasing order. -/
abbrev OpenCoverNerveLevel (n : ℕ) :=
  Σ vertices : Fin (n+1) ↪o A, {x : X // ∀ j, x ∈ U (vertices j)}

private def restrictNerveLevel {n m : ℕ} (f : Fin (n+1) ↪o Fin (m+1)) :
    OpenCoverNerveLevel U m → OpenCoverNerveLevel U n :=
  fun x => ⟨f.trans x.1, x.2.val, fun j => x.2.property (f j)⟩

private theorem continuous_restrictNerveLevel {n m : ℕ}
    (f : Fin (n+1) ↪o Fin (m+1)) : Continuous (restrictNerveLevel U f) := by
  apply continuous_sigma
  intro vertices
  let includeIntersection : {x : X // ∀ j, x ∈ U (vertices j)} →
      {x : X // ∀ j, x ∈ U ((f.trans vertices) j)} :=
    fun x => ⟨x.val, fun j => x.property (f j)⟩
  have h : Continuous includeIntersection := continuous_subtype_val.subtype_mk _
  exact (continuous_sigmaMk (i := f.trans vertices)).comp h

/-- The semisimplicial space of intersections of the open sets `U`. -/
def openCoverNerve : SemiSimplicialObj TopCat.{u} where
  obj n := TopCat.of (OpenCoverNerveLevel U (unop n).len)
  map f := TopCat.ofHom ⟨restrictNerveLevel U (SemiSimplexCategory.homEquiv f.unop),
    continuous_restrictNerveLevel U _⟩
  map_id n := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    rintro ⟨vertices, x⟩
    rfl
  map_comp f g := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    rintro ⟨vertices, x⟩
    change restrictNerveLevel U (SemiSimplexCategory.homEquiv (f ≫ g).unop) ⟨vertices, x⟩ =
      restrictNerveLevel U (SemiSimplexCategory.homEquiv g.unop)
        (restrictNerveLevel U (SemiSimplexCategory.homEquiv f.unop) ⟨vertices, x⟩)
    rw [unop_comp, SemiSimplexCategory.homEquiv_comp]
    rfl

/-- The augmentation is given on each summand by its inclusion into `X`. -/
def openCoverNerveAugmentation :
    openCoverNerve U ⟶ (Functor.const SemiSimplexCategoryᵒᵖ).obj X where
  app _ := TopCat.ofHom ⟨fun x => x.2.val,
    continuous_sigma fun _ => continuous_subtype_val⟩
  naturality _ _ _ := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    rfl

@[simp]
theorem openCoverNerveAugmentation_apply (n : SemiSimplexCategory)
    (x : OpenCoverNerveLevel U n.len) :
    (openCoverNerveAugmentation U).app (op n) x = x.2.val := rfl

/-- The cover condition makes the degree-zero augmentation surjective. -/
theorem openCoverNerveAugmentation_zero_surjective (hU : ∀ x : X, ∃ a, x ∈ U a) :
    Function.Surjective ((openCoverNerveAugmentation U).app (op (SemiSimplexCategory.mk 0))) := by
  intro x
  obtain ⟨a, ha⟩ := hU x
  let vertices : Fin 1 ↪o A := OrderEmbedding.ofStrictMono (fun _ => a) (by
    intro i j hij
    exact (hij.ne (Subsingleton.elim i j)).elim)
  exact ⟨⟨vertices, x, fun _ => ha⟩, rfl⟩

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01
