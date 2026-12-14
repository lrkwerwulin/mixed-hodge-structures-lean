import CodexAIGCPetersSteenbrinkCh05Sec05EuclideanCompactificationNaturality

/-!
# Peters–Steenbrink V, 5.52–5.54: comparison through a common refinement

For certified Euclidean compactifications C and D of the same U, a common
refinement E gives two prescribed pullback isomorphisms C -> E and D -> E
on the actual relative cohomology. Composing the first with the inverse
of the second gives the comparison C -> D below. Its forward map satisfies
the refinement triangle and preserves the specified map to H^n(U).

Existence uses the already stated Euclidean common-refinement theorem,
with one refinement and its two maps valid in every cohomological degree.
All proof terms here reuse existing declarations. In particular, they
inherit the geometric comparison and common-refinement proof obligations.
Independence of the chosen refinement and canonical MHS compatibility are
separate assertions; neither is concluded from these rational comparisons.

-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open CategoryTheory

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

namespace EuclideanCompactification

variable {U : ComplexVariety} {AU : EuclideanAnalytification U}
  {C D E : EuclideanCompactification U AU}

/-- The comparison determined by a specified common refinement: first
pull back from C to E, then invert the prescribed pullback from D to E. -/
def refinementComparisonIso
    (f : ProperCompactificationModification C.toAlgebraic E.toAlgebraic)
    (g : ProperCompactificationModification D.toAlgebraic E.toAlgebraic)
    (n : ℤ) : C.compactBetti n ≅ D.compactBetti n :=
  modificationBettiIso f n ≪≫ (modificationBettiIso g n).symm

/-- The forward arrow is fixed by the actual refinement pullbacks. -/
@[simp] theorem refinementComparisonIso_hom
    (f : ProperCompactificationModification C.toAlgebraic E.toAlgebraic)
    (g : ProperCompactificationModification D.toAlgebraic E.toAlgebraic)
    (n : ℤ) : (refinementComparisonIso f g n).hom =
      f.canonicalBettiMap n ≫ (modificationBettiIso g n).inv := by
  rfl

/-- The prescribed comparison commutes with the two pullbacks to E. -/
theorem refinementComparisonIso_comp_right
    (f : ProperCompactificationModification C.toAlgebraic E.toAlgebraic)
    (g : ProperCompactificationModification D.toAlgebraic E.toAlgebraic)
    (n : ℤ) :
    (refinementComparisonIso f g n).hom ≫ g.canonicalBettiMap n =
      f.canonicalBettiMap n := by
  change ((modificationBettiIso f n).hom ≫ (modificationBettiIso g n).inv) ≫
      (modificationBettiIso g n).hom = (modificationBettiIso f n).hom
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The map H_c^n(U) -> H^n(U) agrees after the comparison through E. -/
theorem refinementComparisonIso_toOrdinary
    (f : ProperCompactificationModification C.toAlgebraic E.toAlgebraic)
    (g : ProperCompactificationModification D.toAlgebraic E.toAlgebraic)
    (n : ℤ) :
    (refinementComparisonIso f g n).hom ≫ D.toOrdinary n = C.toOrdinary n := by
  rw [refinementComparisonIso_hom, Category.assoc,
    ← toOrdinary_eq_via_modificationIso g n, toOrdinary_naturality f n]

/-- Any two certified compactifications admit comparisons induced by ONE
actual common refinement in all degrees. The conclusion identifies these
isomorphisms through the prescribed pullback triangle and preserves the
specified compact-support-to-ordinary maps. -/
theorem exists_refinementComparisonIso
    (C D : EuclideanCompactification U AU) :
    ∃ E : EuclideanCompactification U AU,
      ∃ f : ProperCompactificationModification C.toAlgebraic E.toAlgebraic,
      ∃ g : ProperCompactificationModification D.toAlgebraic E.toAlgebraic,
      ∃ e : ∀ n : ℤ, C.compactBetti n ≅ D.compactBetti n,
        (∀ n : ℤ, (e n).hom ≫ g.canonicalBettiMap n = f.canonicalBettiMap n) ∧
        (∀ n : ℤ, (e n).hom ≫ D.toOrdinary n = C.toOrdinary n) := by
  obtain ⟨E, hf, hg⟩ := euclideanCompactifications_common_refinement C D
  obtain ⟨f⟩ := hf
  obtain ⟨g⟩ := hg
  refine ⟨E, f, g, (fun n => refinementComparisonIso f g n), ?_, ?_⟩
  · intro n
    exact refinementComparisonIso_comp_right f g n
  · intro n
    exact refinementComparisonIso_toOrdinary f g n

/-- Rational compactification independence with compatibility of the
specified map to ordinary cohomology. The stronger theorem above records
the common refinement which produces the isomorphism. -/
theorem compactBetti_independence_toOrdinary
    (C D : EuclideanCompactification U AU) (n : ℤ) :
    ∃ e : C.compactBetti n ≅ D.compactBetti n,
      e.hom ≫ D.toOrdinary n = C.toOrdinary n := by
  obtain ⟨_E, _f, _g, e, _htriangle, hord⟩ := exists_refinementComparisonIso C D
  exact ⟨e n, hord n⟩

end EuclideanCompactification
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
