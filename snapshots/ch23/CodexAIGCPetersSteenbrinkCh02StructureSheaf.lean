import CodexAIGCPetersSteenbrinkCh02QuotientCharts
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Topology.Sheaves.LocalPredicate

/-! The actual holomorphic structure sheaf of the quotient-chart model.
Its sections on an open set are complex functions analytic on the local
finite covers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02.VManifold

open CategoryTheory TopologicalSpace Opposite

variable (X : VManifold)

/-- The algebra of holomorphic sections on an open set of a V-manifold. -/
def holomorphicFunctions (U : Opens X.space) : Subalgebra ℂ (U → ℂ) where
  carrier := {f | X.IsHolomorphic U f}
  zero_mem' := by sorry
  one_mem' := by sorry
  add_mem' := by sorry
  mul_mem' := by sorry
  algebraMap_mem' := by sorry

/-- The restriction is composition with the actual inclusion of open sets. -/
def restrictHolomorphic {U V : Opens X.space} (h : U ≤ V) :
    holomorphicFunctions X V →ₐ[ℂ] holomorphicFunctions X U where
  toFun f := ⟨fun x => f.val ⟨x, h x.property⟩, by sorry⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The structure presheaf, using actual restrictions of the functions. -/
def holomorphicRingPresheaf : TopCat.Presheaf CommRingCat X.space where
  obj U := CommRingCat.of (holomorphicFunctions X U.unop)
  map f := CommRingCat.ofHom (restrictHolomorphic X (leOfHom f.unop)).toRingHom
  map_id := by
    intro U
    ext f x
    rfl
  map_comp := by
    intro U V W f g
    ext a x
    rfl

/-- The structure sheaf. Compatible families glue as complex functions,
and analyticity is local on each chart. -/
def holomorphicRingSheaf : TopCat.Sheaf CommRingCat X.space :=
  ⟨holomorphicRingPresheaf X, by sorry⟩

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02.VManifold
