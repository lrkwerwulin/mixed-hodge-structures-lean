import CodexAIGCLocalDeRhamComplex
import CodexAIGCLocalPullbackLaws
import Mathlib.Topology.Category.TopCat.Opens

/-! The genuine de Rham presheaf on open subsets of a real normed space.
Restrictions are actual identity-map pullbacks and satisfy the presheaf
laws by the previously proved derivative and pullback identities. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance presheafDomainHasQuotient (U : Set E) (n : ℕ) :
    HasQuotient (SmoothFormOnRaw E U n) (Submodule ℝ (SmoothFormOnRaw E U n)) :=
  Submodule.hasQuotient (R := ℝ) (M := SmoothFormOnRaw E U n)

def deRhamRestriction {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) :
    deRhamComplexOn hV ⟶ deRhamComplexOn hU :=
  deRhamPullback hU hV id contDiffOn_id (fun _ hx => hUV hx)

theorem deRhamRestriction_id {U : Set E} (hU : IsOpen U) :
    deRhamRestriction hU hU (Set.Subset.refl U) = 𝟙 (deRhamComplexOn hU) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  exact pullbackOn_id hU.uniqueDiffOn n

theorem deRhamRestriction_comp {U V W : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    (hUV : U ⊆ V) (hVW : V ⊆ W) :
    deRhamRestriction hV hW hVW ≫ deRhamRestriction hU hV hUV =
      deRhamRestriction hU hW (hUV.trans hVW) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  exact (pullbackOn_comp hU.uniqueDiffOn hV.uniqueDiffOn
    id contDiffOn_id (fun _ hx => hUV hx)
    id contDiffOn_id (fun _ hx => hVW hx) n).symm

def deRhamPresheaf : (Opens E)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} ℝ) ℕ where
  obj U := deRhamComplexOn U.unop.isOpen
  map {U V} f := deRhamRestriction V.unop.isOpen U.unop.isOpen f.unop.le
  map_id U := deRhamRestriction_id U.unop.isOpen
  map_comp {U V W} f g :=
    (deRhamRestriction_comp W.unop.isOpen V.unop.isOpen U.unop.isOpen
      g.unop.le f.unop.le).symm

@[simp] theorem deRhamPresheaf_obj (U : Opens E) :
    (deRhamPresheaf (E := E)).obj (op U) = deRhamComplexOn U.isOpen := rfl

end CodexAIGC.MixedHodge.LocalDifferentialForms
