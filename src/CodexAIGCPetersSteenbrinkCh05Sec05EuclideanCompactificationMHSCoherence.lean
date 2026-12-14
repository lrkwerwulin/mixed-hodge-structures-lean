import CodexAIGCPetersSteenbrinkCh05Sec05EuclideanCompactificationCoherence
import CodexAIGCPetersSteenbrinkCh05Sec05SpecifiedModificationMHS
import CodexAIGCPetersSteenbrinkCh05Sec05CompactSupportMHSNaturality

/-!
# Peters–Steenbrink V, 5.53–5.54: coherence for fixed mixed Hodge structures

The structures on the endpoints and the common refinement are supplied
explicitly. Both legs must satisfy the existing Proposition553MHSGoal,
so their forward maps are the actual prescribed relative pullbacks.
Composing one MHS isomorphism with the inverse of the other gives a
comparison whose underlying rational isomorphism is the one already
constructed from the common refinement.

Fixed endpoint structures permit comparison of two different refinements
even when their intermediate MHS differ. Faithfulness of the existing
forgetful functor and the previously stated rational coherence identify
the MHS comparisons. No canonical geometric MHS or automatic compatibility
of arbitrary filtrations is asserted. Geometric proof obligations inherited
from the rational comparison remain explicit in the dependency audit.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

namespace EuclideanCompactification

variable {U : ComplexVariety} {AU : EuclideanAnalytification U}
  {C D E F : EuclideanCompactification U AU}

section Degree
variable {n : ℤ}
  {HC : MixedStructureOnRelative C.toAlgebraic.boundaryInclusion n}
  {HD : MixedStructureOnRelative D.toAlgebraic.boundaryInclusion n}
  {HE : MixedStructureOnRelative E.toAlgebraic.boundaryInclusion n}
  {HF : MixedStructureOnRelative F.toAlgebraic.boundaryInclusion n}

/-- The actual MHS comparison supplied by two compatible legs to one
common refinement. Its existence remains conditional on the fixed MHS
comparison hypotheses, not on an arbitrary choice of filtrations. -/
def refinementMHSComparisonIso
    (f : ProperCompactificationModification C.toAlgebraic E.toAlgebraic)
    (g : ProperCompactificationModification D.toAlgebraic E.toAlgebraic)
    (hf : f.Proposition553MHSGoal n HC HE)
    (hg : g.Proposition553MHSGoal n HD HE) :
    compactSupportMixedObject HC ≅ compactSupportMixedObject HD :=
  f.specifiedMHSIso n hf ≪≫ (g.specifiedMHSIso n hg).symm

/-- The forward linear map is exactly the existing rational comparison;
the inverse on the second leg is forced by its specified forward map. -/
theorem refinementMHSComparisonIso_hom_linear
    (f : ProperCompactificationModification C.toAlgebraic E.toAlgebraic)
    (g : ProperCompactificationModification D.toAlgebraic E.toAlgebraic)
    (hf : f.Proposition553MHSGoal n HC HE)
    (hg : g.Proposition553MHSGoal n HD HE) :
    (refinementMHSComparisonIso f g hf hg).hom.linear =
      (refinementComparisonIso f g n).hom.hom := by
  change (g.specifiedMHSIso n hg).inv.linear.comp
      (f.specifiedMHSIso n hf).hom.linear =
    (modificationBettiIso g n).inv.hom.comp (f.canonicalBettiMap n).hom
  rw [f.specifiedMHSIso_hom_linear n hf,
    g.specifiedMHSIso_inv_linear n hg (modificationBettiIso g n) rfl]

/-- The existing faithful forgetful functor recovers the specified
rational isomorphism, including its inverse. -/
theorem refinementMHSComparisonIso_forget_eq
    (f : ProperCompactificationModification C.toAlgebraic E.toAlgebraic)
    (g : ProperCompactificationModification D.toAlgebraic E.toAlgebraic)
    (hf : f.Proposition553MHSGoal n HC HE)
    (hg : g.Proposition553MHSGoal n HD HE) :
    (FieldMixedHodgeCat.forget (K := ℚ)).mapIso
        (refinementMHSComparisonIso f g hf hg) = refinementComparisonIso f g n := by
  apply Iso.ext
  apply ModuleCat.hom_ext
  exact refinementMHSComparisonIso_hom_linear f g hf hg

/-- The fixed endpoint MHS comparisons agree for different refinements.
No compatibility between the two intermediate MHS is assumed: their
four specified legs and rational comparison independence suffice. -/
theorem refinementMHSComparisonIso_independent
    (f : ProperCompactificationModification C.toAlgebraic E.toAlgebraic)
    (g : ProperCompactificationModification D.toAlgebraic E.toAlgebraic)
    (f' : ProperCompactificationModification C.toAlgebraic F.toAlgebraic)
    (g' : ProperCompactificationModification D.toAlgebraic F.toAlgebraic)
    (hf : f.Proposition553MHSGoal n HC HE)
    (hg : g.Proposition553MHSGoal n HD HE)
    (hf' : f'.Proposition553MHSGoal n HC HF)
    (hg' : g'.Proposition553MHSGoal n HD HF) :
    refinementMHSComparisonIso f g hf hg =
      refinementMHSComparisonIso f' g' hf' hg' := by
  apply Iso.ext
  apply fieldMixedHodgeMorphism_ext
  rw [refinementMHSComparisonIso_hom_linear,
    refinementMHSComparisonIso_hom_linear,
    refinementComparisonIso_independent f g f' g' n]

/-- The prescribed map to ordinary cohomology is unchanged by this
MHS comparison. The ordinary-cohomology MHS is not chosen by this lemma. -/
theorem refinementMHSComparisonIso_toOrdinary
    (f : ProperCompactificationModification C.toAlgebraic E.toAlgebraic)
    (g : ProperCompactificationModification D.toAlgebraic E.toAlgebraic)
    (hf : f.Proposition553MHSGoal n HC HE)
    (hg : g.Proposition553MHSGoal n HD HE) :
    (FieldMixedHodgeCat.forget (K := ℚ)).map
        (refinementMHSComparisonIso f g hf hg).hom ≫ D.toOrdinary n =
      C.toOrdinary n := by
  change ((FieldMixedHodgeCat.forget (K := ℚ)).mapIso
    (refinementMHSComparisonIso f g hf hg)).hom ≫ D.toOrdinary n = C.toOrdinary n
  rw [refinementMHSComparisonIso_forget_eq]
  exact refinementComparisonIso_toOrdinary f g n

/-- Equal legs with the same fixed MHS comparison give identity. -/
theorem refinementMHSComparisonIso_refl
    (f : ProperCompactificationModification C.toAlgebraic E.toAlgebraic)
    (hf : f.Proposition553MHSGoal n HC HE) :
    refinementMHSComparisonIso f f hf hf = Iso.refl (compactSupportMixedObject HC) := by
  apply Iso.ext
  change (f.specifiedMHSIso n hf).hom ≫ (f.specifiedMHSIso n hf).inv =
    𝟙 (compactSupportMixedObject HC)
  exact (f.specifiedMHSIso n hf).hom_inv_id

/-- Swapping the two specified MHS comparisons gives the inverse. -/
theorem refinementMHSComparisonIso_symm
    (f : ProperCompactificationModification C.toAlgebraic E.toAlgebraic)
    (g : ProperCompactificationModification D.toAlgebraic E.toAlgebraic)
    (hf : f.Proposition553MHSGoal n HC HE)
    (hg : g.Proposition553MHSGoal n HD HE) :
    (refinementMHSComparisonIso f g hf hg).symm =
      refinementMHSComparisonIso g f hg hf := by
  rfl

/-- Three MHS comparisons to one fixed intermediate MHS satisfy the
composition law in the actual mixed Hodge category. -/
theorem refinementMHSComparisonIso_trans
    (f : ProperCompactificationModification C.toAlgebraic E.toAlgebraic)
    (g : ProperCompactificationModification D.toAlgebraic E.toAlgebraic)
    (h : ProperCompactificationModification F.toAlgebraic E.toAlgebraic)
    (hf : f.Proposition553MHSGoal n HC HE)
    (hg : g.Proposition553MHSGoal n HD HE)
    (hh : h.Proposition553MHSGoal n HF HE) :
    refinementMHSComparisonIso f g hf hg ≪≫ refinementMHSComparisonIso g h hg hh =
      refinementMHSComparisonIso f h hf hh := by
  apply Iso.ext
  change ((f.specifiedMHSIso n hf).hom ≫ (g.specifiedMHSIso n hg).inv) ≫
      ((g.specifiedMHSIso n hg).hom ≫ (h.specifiedMHSIso n hh).inv) =
    (f.specifiedMHSIso n hf).hom ≫ (h.specifiedMHSIso n hh).inv
  rw [Category.assoc, ← Category.assoc (g.specifiedMHSIso n hg).inv,
    Iso.inv_hom_id, Category.id_comp]

/-- One MHS-compatible common refinement supplies a unique endpoint MHS
isomorphism whose linear map agrees with EVERY prescribed rational span.
No MHS on those other intermediate refinements needs to be supplied. -/
theorem exists_unique_refinementMHSComparisonIso
    (f : ProperCompactificationModification C.toAlgebraic E.toAlgebraic)
    (g : ProperCompactificationModification D.toAlgebraic E.toAlgebraic)
    (hf : f.Proposition553MHSGoal n HC HE)
    (hg : g.Proposition553MHSGoal n HD HE) :
    ∃! e : compactSupportMixedObject HC ≅ compactSupportMixedObject HD,
      ∀ (F : EuclideanCompactification U AU)
        (f' : ProperCompactificationModification C.toAlgebraic F.toAlgebraic)
        (g' : ProperCompactificationModification D.toAlgebraic F.toAlgebraic),
        e.hom.linear = (refinementComparisonIso f' g' n).hom.hom := by
  refine ⟨refinementMHSComparisonIso f g hf hg, ?_, ?_⟩
  · intro F f' g'
    rw [refinementMHSComparisonIso_hom_linear,
      refinementComparisonIso_independent f g f' g' n]
  · intro e he
    apply Iso.ext
    exact fieldMixedHodgeMorphism_ext
      ((he E f g).trans (refinementMHSComparisonIso_hom_linear f g hf hg).symm)

end Degree

/-- The full Proposition 5.54 target is independent of the endpoint
compactification under the two supplied MHS comparisons to a common
refinement. Both the weight bounds and the prescribed map to the SAME
ordinary-cohomology MHS are transported; no geometric MHS is chosen. -/
theorem proposition554Goal_iff_of_common_refinement_mhs
    (f : ProperCompactificationModification C.toAlgebraic E.toAlgebraic)
    (g : ProperCompactificationModification D.toAlgebraic E.toAlgebraic)
    (k : ℕ)
    (HC : MixedStructureOnRelative C.toAlgebraic.boundaryInclusion (k : ℤ))
    (HD : MixedStructureOnRelative D.toAlgebraic.boundaryInclusion (k : ℤ))
    (HE : MixedStructureOnRelative E.toAlgebraic.boundaryInclusion (k : ℤ))
    (HU : AbsoluteMixed AU.analytic.space (k : ℤ))
    (hf : f.Proposition553MHSGoal (k : ℤ) HC HE)
    (hg : g.Proposition553MHSGoal (k : ℤ) HD HE) :
    C.Proposition554Goal k HC HU ↔ D.Proposition554Goal k HD HU := by
  constructor
  · intro hC
    exact proposition554Goal_of_mhs_iso k HD HC HU
      (refinementMHSComparisonIso g f hg hf)
      (refinementMHSComparisonIso_toOrdinary g f hg hf) hC
  · intro hD
    exact proposition554Goal_of_mhs_iso k HC HD HU
      (refinementMHSComparisonIso f g hf hg)
      (refinementMHSComparisonIso_toOrdinary f g hf hg) hD

end EuclideanCompactification
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
