import CodexAIGCPetersSteenbrinkCh05Sec05EuclideanCompactificationIndependence
import CodexAIGCPetersSteenbrinkCh05Sec05ModificationFunctoriality

/-!
# Peters–Steenbrink V, 5.52–5.54: independence of the common refinement

All spaces in the geometric assertions below are certified Euclidean
realizations. Two modifications over the same open have the same actual
continuous ambient and boundary maps. The geometric uniqueness proof is
deferred: it requires that the algebraically dense open has dense image
in the certified Euclidean topology, and that the target is Hausdorff.
No equality of scheme morphisms is asserted; nilpotents can obstruct it.

The subsequent coherence statements use the specified relative pullbacks,
their existing square functoriality, and the Euclidean comparison-isomorphism
statement. A further refinement leaves the comparison unchanged, and any
two common refinements produce the same rational isomorphism. Neither the
canonical geometric MHS nor compatibility with it is constructed here.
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
  {C D E F : EuclideanCompactification U AU}

/-- Two modifications between the same certified compactifications have
equal actual continuous maps. For the ambient maps, agreement on the
Euclidean dense open and the Hausdorff target give uniqueness; boundary
uniqueness then follows from the target closed embedding. Establishing
Euclidean density from `openDense` is an unproved geometric obligation,
not a coercion from scheme-topological density. -/
theorem modification_analytic_unique
    (f g : ProperCompactificationModification C.toAlgebraic D.toAlgebraic) :
    f.modification.analytic = g.modification.analytic ∧
      f.boundaryMap.analytic = g.boundaryMap.analytic := by
  sorry

/-- Equality of the actual continuous squares identifies their prescribed
relative cohomology maps; no equality of scheme morphisms is needed. -/
theorem modificationBettiMap_unique
    (f g : ProperCompactificationModification C.toAlgebraic D.toAlgebraic)
    (n : ℤ) : f.canonicalBettiMap n = g.canonicalBettiMap n := by
  obtain ⟨hambient, hboundary⟩ := modification_analytic_unique f g
  exact f.canonicalBettiMap_congr g hambient hboundary n

/-- The associated rational isomorphism is fixed by the actual pullback. -/
theorem modificationBettiIso_unique
    (f g : ProperCompactificationModification C.toAlgebraic D.toAlgebraic)
    (n : ℤ) : modificationBettiIso f n = modificationBettiIso g n := by
  apply Iso.ext
  exact modificationBettiMap_unique f g n

/-- Pulling both legs of a specified span back along one further
modification leaves its comparison unchanged. Cancellation is through
the refinement isomorphism, not through the map to ordinary cohomology. -/
theorem refinementComparisonIso_refine
    (f : ProperCompactificationModification C.toAlgebraic E.toAlgebraic)
    (g : ProperCompactificationModification D.toAlgebraic E.toAlgebraic)
    (h : ProperCompactificationModification E.toAlgebraic F.toAlgebraic)
    (n : ℤ) :
    refinementComparisonIso (f.comp h) (g.comp h) n =
      refinementComparisonIso f g n := by
  apply Iso.ext
  apply (cancel_mono (modificationBettiIso (g.comp h) n).hom).1
  change (refinementComparisonIso (f.comp h) (g.comp h) n).hom ≫
      (g.comp h).canonicalBettiMap n =
    (refinementComparisonIso f g n).hom ≫ (g.comp h).canonicalBettiMap n
  calc
    (refinementComparisonIso (f.comp h) (g.comp h) n).hom ≫
        (g.comp h).canonicalBettiMap n = (f.comp h).canonicalBettiMap n :=
      refinementComparisonIso_comp_right (f.comp h) (g.comp h) n
    _ = f.canonicalBettiMap n ≫ h.canonicalBettiMap n :=
      f.canonicalBettiMap_comp h n
    _ = ((refinementComparisonIso f g n).hom ≫ g.canonicalBettiMap n) ≫
        h.canonicalBettiMap n := by rw [refinementComparisonIso_comp_right]
    _ = (refinementComparisonIso f g n).hom ≫
        (g.comp h).canonicalBettiMap n := by
      rw [ProperCompactificationModification.canonicalBettiMap_comp, Category.assoc]

/-- Any two common refinements give the same rational comparison. A
common refinement of their sources is supplied by the existing geometric
existence statement. Its two composites to each endpoint have the same
actual continuous maps by `modification_analytic_unique`. -/
theorem refinementComparisonIso_independent
    (f : ProperCompactificationModification C.toAlgebraic E.toAlgebraic)
    (g : ProperCompactificationModification D.toAlgebraic E.toAlgebraic)
    (f' : ProperCompactificationModification C.toAlgebraic F.toAlgebraic)
    (g' : ProperCompactificationModification D.toAlgebraic F.toAlgebraic)
    (n : ℤ) : refinementComparisonIso f g n = refinementComparisonIso f' g' n := by
  obtain ⟨G, hr, hs⟩ := euclideanCompactifications_common_refinement E F
  obtain ⟨r⟩ := hr
  obtain ⟨s⟩ := hs
  calc
    refinementComparisonIso f g n =
        refinementComparisonIso (f.comp r) (g.comp r) n :=
      (refinementComparisonIso_refine f g r n).symm
    _ = refinementComparisonIso (f'.comp s) (g'.comp s) n := by
      unfold refinementComparisonIso
      rw [modificationBettiIso_unique (f.comp r) (f'.comp s) n,
        modificationBettiIso_unique (g.comp r) (g'.comp s) n]
    _ = refinementComparisonIso f' g' n :=
      refinementComparisonIso_refine f' g' s n

/-- A span with equal legs gives the identity comparison. -/
theorem refinementComparisonIso_refl
    (f : ProperCompactificationModification C.toAlgebraic E.toAlgebraic)
    (n : ℤ) : refinementComparisonIso f f n = Iso.refl (C.compactBetti n) := by
  apply Iso.ext
  change (modificationBettiIso f n).hom ≫ (modificationBettiIso f n).inv =
    𝟙 (C.compactBetti n)
  exact (modificationBettiIso f n).hom_inv_id

/-- Reversing the two legs gives the inverse comparison. -/
theorem refinementComparisonIso_symm
    (f : ProperCompactificationModification C.toAlgebraic E.toAlgebraic)
    (g : ProperCompactificationModification D.toAlgebraic E.toAlgebraic)
    (n : ℤ) :
    (refinementComparisonIso f g n).symm = refinementComparisonIso g f n := by
  rfl

/-- Comparisons through a single common refinement satisfy the cocycle
identity. Independence above permits replacement of that refinement. -/
theorem refinementComparisonIso_trans
    (f : ProperCompactificationModification C.toAlgebraic E.toAlgebraic)
    (g : ProperCompactificationModification D.toAlgebraic E.toAlgebraic)
    (h : ProperCompactificationModification F.toAlgebraic E.toAlgebraic)
    (n : ℤ) :
    refinementComparisonIso f g n ≪≫ refinementComparisonIso g h n =
      refinementComparisonIso f h n := by
  apply Iso.ext
  change ((modificationBettiIso f n).hom ≫ (modificationBettiIso g n).inv) ≫
      ((modificationBettiIso g n).hom ≫ (modificationBettiIso h n).inv) =
    (modificationBettiIso f n).hom ≫ (modificationBettiIso h n).inv
  rw [Category.assoc, ← Category.assoc (modificationBettiIso g n).inv,
    Iso.inv_hom_id, Category.id_comp]

/-- There is a unique rational isomorphism that agrees with the prescribed
comparison for every common refinement. This uniqueness is restricted to
those actual comparison maps; compatibility with H_c -> H alone would not
characterize an arbitrary isomorphism. -/
theorem exists_unique_refinementComparisonIso
    (C D : EuclideanCompactification U AU) (n : ℤ) :
    ∃! e : C.compactBetti n ≅ D.compactBetti n,
      ∀ (E : EuclideanCompactification U AU)
        (f : ProperCompactificationModification C.toAlgebraic E.toAlgebraic)
        (g : ProperCompactificationModification D.toAlgebraic E.toAlgebraic),
        e = refinementComparisonIso f g n := by
  obtain ⟨E, hf, hg⟩ := euclideanCompactifications_common_refinement C D
  obtain ⟨f⟩ := hf
  obtain ⟨g⟩ := hg
  refine ⟨refinementComparisonIso f g n, ?_, ?_⟩
  · intro F f' g'
    exact refinementComparisonIso_independent f g f' g' n
  · intro e he
    exact he E f g

end EuclideanCompactification
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
