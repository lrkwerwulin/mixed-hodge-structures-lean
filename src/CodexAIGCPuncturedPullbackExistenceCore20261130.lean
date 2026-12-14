import CodexAIGCPuncturedPullbackExistingForms20261130

/-!
# Constructed pullback on the actual punctured-form section spaces

The linear maps in this file reuse the original project's holomorphic
pullback on open sets, followed by restriction to the actual punctured
section domain. Their restriction, differential and logarithmic inclusion
laws no longer require an existential punctured pullback assumption.
The logarithmic comparison still inherits the existing
`exists_logPullbackSections` dependency, as its statement uses that
specified Chapter-IV logarithmic map. The optional general set-domain
pullback from this continuation is not a dependency of this construction.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace Opposite

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
namespace PuncturedPullback

/-- The boundary inverse-image equality also gives the corresponding
set-level mapping condition for the interiors of the section domains. -/
theorem mapsTo_interior {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (O : Opens C.ambient.analytic.space) :
    Set.MapsTo P.map
      (interior ((Opens.comap P.map.hom O : Set E.ambient.analytic.space) ∩
        E.divisor.analytic.openComplement))
      (interior ((O : Set C.ambient.analytic.space) ∩ C.divisor.analytic.openComplement)) := by
  intro y hy
  rw [((Opens.comap P.map.hom O).isOpen.inter
    E.divisor.analytic.openComplement.isOpen).interior_eq] at hy
  rw [(O.isOpen.inter C.divisor.analytic.openComplement.isOpen).interior_eq]
  exact ⟨hy.1, map_mem_openComplement P hy.2⟩

/-- Actual pullback on the section spaces used in the punctured-form
presheaf, with the exact original source and target section domains. -/
def sectionMap {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ) :
    Sections C.divisor.analytic O p →ₗ[ℂ]
      Sections E.divisor.analytic (Opens.comap P.map.hom O) p :=
  ExistingForms.sectionMap P O p

theorem sectionMap_law {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ) :
    Law P O p (sectionMap P O p) :=
  ExistingForms.sectionMap_law P O p

/-- Existence of normalized punctured pullback is now a proved theorem,
with the constructed section map as its witness. -/
theorem existsNormalized {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) : ExistsNormalized P :=
  fun O p => ⟨sectionMap P O p, sectionMap_law P O p⟩

theorem existsUniqueNormalized {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ) :
    ∃! A : Sections C.divisor.analytic O p →ₗ[ℂ]
      Sections E.divisor.analytic (Opens.comap P.map.hom O) p, Law P O p A :=
  existsUnique_of_exists P (existsNormalized P) O p

theorem sectionMap_restriction {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) {O W : Opens C.ambient.analytic.space}
    (hWO : W ≤ O) (p : ℕ) (a : Sections C.divisor.analytic O p) :
    formRestrict E.ambient.analytic
        (Set.inter_subset_inter_left _ (show
          (Opens.comap P.map.hom W : Set E.ambient.analytic.space) ⊆
            Opens.comap P.map.hom O from fun y hy => hWO hy)) p (sectionMap P O p a) =
      sectionMap P W p
        (formRestrict C.ambient.analytic (Set.inter_subset_inter_left _ hWO) p a) :=
  restriction P hWO p (sectionMap P O p) (sectionMap P W p)
    (sectionMap_law P O p) (sectionMap_law P W p) a

theorem sectionMap_derivative {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ)
    (a : Sections C.divisor.analytic O p) :
    formDerivative E.ambient.analytic
      ((Opens.comap P.map.hom O : Set E.ambient.analytic.space) ∩
        E.divisor.analytic.openComplement) p (sectionMap P O p a) =
      sectionMap P O (p+1)
        (formDerivative C.ambient.analytic
          ((O : Set C.ambient.analytic.space) ∩ C.divisor.analytic.openComplement) p a) :=
  derivative P O p (sectionMap P O p) (sectionMap P O (p+1))
    (sectionMap_law P O p) (sectionMap_law P O (p+1)) a

end PuncturedPullback
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
