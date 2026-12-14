/-
Adapted from StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/FiberNeighborhoods.lean
in AxiomMath/Stacks at c496df0d9beea9deaeabcea8492605f9a0a2313b (Apache-2.0).
-/
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.CategoryTheory.Filtered.Final

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.ProperBaseChange

universe v u

variable {X Y : TopCat.{v}}

/-- Open neighborhoods of a subset, ordered by inclusion. -/
abbrev OpenNeighborhood (K : Set X) := {U : Opens X // K ⊆ (U : Set X)}

def neighborhoodInclusion (K : Set X) : OpenNeighborhood K ⥤ Opens X where
  obj U := U.val
  map a := homOfLE (leOfHom a)

/-- The preimages of neighborhoods of a point are cofinal among the
neighborhoods of its fiber for a closed map. -/
theorem exists_preimage_neighborhood_le (f : X ⟶ Y) (y : Y) (hf : IsClosedMap f)
    (U : Opens X) (hU : f ⁻¹' ({y} : Set Y) ⊆ (U : Set X)) :
    ∃ V : Opens Y, y ∈ V ∧ (Opens.map f).obj V ≤ U := by
  let V : Opens Y := ⟨(f '' (U : Set X)ᶜ)ᶜ, (hf _ U.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨V, ?_, ?_⟩
  · rintro ⟨x, hx, hxy⟩
    exact hx (hU (show f x = y from hxy))
  · intro x hx
    change f x ∉ f '' (U : Set X)ᶜ at hx
    by_contra hxU
    exact hx ⟨x, hxU, rfl⟩

def preimageNeighborhood (f : X ⟶ Y) (y : Y) :
    OpenNhds y ⥤ OpenNeighborhood (f ⁻¹' ({y} : Set Y)) where
  obj V := ⟨(Opens.map f).obj V.val, fun x hx => by
    change f x = y at hx
    change f x ∈ V.val
    exact hx.symm ▸ V.property⟩
  map a := homOfLE (leOfHom ((Opens.map f).map ((OpenNhds.inclusion y).map a)))

theorem preimageNeighborhood_op_final (f : X ⟶ Y) (y : Y) (hf : IsClosedMap f) :
    (preimageNeighborhood f y).op.Final := by
  apply Functor.final_of_exists_of_isFiltered
  · intro U
    obtain ⟨V, hV, hVU⟩ := exists_preimage_neighborhood_le f y hf U.unop.val U.unop.property
    exact ⟨op ⟨V, hV⟩, ⟨(homOfLE hVU).op⟩⟩
  · intro U V a b
    exact ⟨V, 𝟙 V, Subsingleton.elim _ _⟩

variable {C : Type u} [Category.{v} C] [HasColimits C]

/-- The stalk of the direct image is the colimit of sections over
all open neighborhoods of the fiber. -/
def stalkPushforwardIso (f : X ⟶ Y) (y : Y) (hf : IsClosedMap f)
    (F : X.Presheaf C) :
    ((TopCat.Presheaf.pushforward C f).obj F).stalk y ≅
      colimit ((neighborhoodInclusion (f ⁻¹' ({y} : Set Y))).op ⋙ F) := by
  haveI := preimageNeighborhood_op_final f y hf
  exact Functor.Final.colimitIso (preimageNeighborhood f y).op
    ((neighborhoodInclusion (f ⁻¹' ({y} : Set Y))).op ⋙ F)

@[reassoc]
theorem germ_comp_stalkPushforwardIso (f : X ⟶ Y) (y : Y) (hf : IsClosedMap f)
    (F : X.Presheaf C) (V : Opens Y) (hy : y ∈ V) :
    ((TopCat.Presheaf.pushforward C f).obj F).germ V y hy ≫ (stalkPushforwardIso f y hf F).hom =
      colimit.ι ((neighborhoodInclusion (f ⁻¹' ({y} : Set Y))).op ⋙ F)
        (op ((preimageNeighborhood f y).obj ⟨V, hy⟩)) := by
  haveI := preimageNeighborhood_op_final f y hf
  exact Functor.Final.ι_colimitIso_hom (preimageNeighborhood f y).op
    ((neighborhoodInclusion (f ⁻¹' ({y} : Set Y))).op ⋙ F) (op ⟨V, hy⟩)

#print axioms preimageNeighborhood_op_final
#print axioms germ_comp_stalkPushforwardIso

end CodexAIGC.ProperBaseChange
