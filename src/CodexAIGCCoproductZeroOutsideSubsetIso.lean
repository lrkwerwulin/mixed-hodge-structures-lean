import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-! Prepared and unverified: a genuine coproduct may be restricted to a
subset when every omitted object is actually zero. The canonical maps
and both inverse laws are derived from coproduct universal properties.
Applying this to a proved finite diagonal support will avoid requiring
global sections to preserve arbitrary infinite coproducts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.ExactFunctorFiltrations
variable {C J : Type*} [Category* C] [HasZeroMorphisms C]
  (A : J → C) (s : Set J) [HasCoproduct A] [HasCoproduct (fun j : s => A j.val)]

def subsetCoproductInclusion : (∐ (fun j : s => A j.val)) ⟶ ∐ A :=
  Sigma.desc (fun j => Sigma.ι A j.val)

def subsetCoproductProjection : (∐ A) ⟶ ∐ (fun j : s => A j.val) := by
  classical
  exact Sigma.desc (fun j => if h : j ∈ s then
    Sigma.ι (fun k : s => A k.val) ⟨j,h⟩ else 0)

omit [HasZeroMorphisms C] in
@[reassoc]
lemma subsetCoproductInclusion_ι (j : s) :
    Sigma.ι (fun k : s => A k.val) j ≫ subsetCoproductInclusion A s =
      Sigma.ι A j.val := by simp [subsetCoproductInclusion]

@[reassoc]
lemma subsetCoproductProjection_ι (j : J) (hj : j ∈ s) :
    Sigma.ι A j ≫ subsetCoproductProjection A s =
      Sigma.ι (fun k : s => A k.val) ⟨j,hj⟩ := by
  classical
  simp [subsetCoproductProjection,hj]

def coproductZeroOutsideSubsetIso (h : ∀ j, j ∉ s → IsZero (A j)) :
    (∐ A) ≅ ∐ (fun j : s => A j.val) where
  hom := subsetCoproductProjection A s
  inv := subsetCoproductInclusion A s
  hom_inv_id := by
    classical
    apply Sigma.hom_ext
    intro j
    by_cases hj : j ∈ s
    · rw [← Category.assoc,subsetCoproductProjection_ι A s j hj,
        subsetCoproductInclusion_ι,Category.comp_id]
    · exact (h j hj).eq_of_src _ _
  inv_hom_id := by
    apply Sigma.hom_ext
    intro j
    simp [← Category.assoc,subsetCoproductInclusion_ι,
      subsetCoproductProjection_ι A s j.val j.property]

end CodexAIGC.MixedHodge.ExactFunctorFiltrations
