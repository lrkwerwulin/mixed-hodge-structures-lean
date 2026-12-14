import CodexAIGCKoszulFiniteTransitionHomology
import CodexAIGCCanonicalTruncationComparison

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.KoszulFiniteQuotientHomology

open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

abbrev quotient (p : ℕ) : CochainComplex (ModuleSheaf ℚ X.space) ℤ :=
  cokernel (koszulTransition D p)

theorem finite_strictLE (p : ℕ) : (koszulComplex D p).IsStrictlyLE (p : ℤ) := by
  apply (CochainComplex.isStrictlyLE_iff _ _).2
  intro n hn
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
  exact ((koszulModel D p).above q (by omega)).of_iso
    ((koszulModel D p).complex.extendXIso ComplexShape.embeddingUpNat rfl)

private theorem high_homology_zero (p : ℕ) (n : ℤ) (hn : (p : ℤ) < n) :
    IsZero ((koszulComplex D p).homology n) := by
  letI := finite_strictLE D p
  exact ((koszulComplex D p).sc n).isZero_homology_of_isZero_X₂
    ((koszulComplex D p).isZero_of_isStrictlyLE (p : ℤ) n hn)

private theorem negative_homology_zero (p : ℕ) (n : ℤ) (hn : n < 0) :
    IsZero ((koszulComplex D p).homology n) := by
  letI : (koszulComplex D p).IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE
      ((koszulModel D p).complex.extend ComplexShape.embeddingUpNat) 0
    infer_instance
  exact ((koszulComplex D p).sc n).isZero_homology_of_isZero_X₂
    ((koszulComplex D p).isZero_of_isStrictlyGE 0 n hn)

/-- The actual finite transition stabilizes all integer degrees at most
its source stage. Negative degrees use the genuine zero terms. -/
theorem transition_quasiIsoAt (p : ℕ) (n : ℤ) (hn : n ≤ (p : ℤ)) :
    QuasiIsoAt (koszulTransition D p) n := by
  by_cases hneg : n < 0
  · apply (quasiIsoAt_iff_isIso_homologyMap _ _).2
    exact (negative_homology_zero D p n hneg).isIso
      (negative_homology_zero D (p+1) n hneg) _
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    exact KoszulFiniteTransitionHomology.quasiIsoAt D p q (by omega)

theorem quotient_strictLE (p : ℕ) :
    (quotient D p).IsStrictlyLE ((p+1 : ℕ) : ℤ) := by
  letI := finite_strictLE D (p+1)
  apply (CochainComplex.isStrictlyLE_iff _ _).2
  intro n hn
  letI : Epi ((cokernel.π (koszulTransition D p)).f n) :=
    inferInstanceAs (Epi ((HomologicalComplex.eval (ModuleSheaf ℚ X.space) (.up ℤ) n).map
      (cokernel.π (koszulTransition D p))))
  exact IsZero.of_epi ((cokernel.π (koszulTransition D p)).f n)
    ((koszulComplex D (p+1)).isZero_of_isStrictlyLE ((p+1 : ℕ) : ℤ) n hn)

theorem lower_homology_zero (p : ℕ) (n : ℤ) (hn : n < ((p+1 : ℕ) : ℤ)) :
    IsZero ((quotient D p).homology n) := by
  let s := koszulTransition D p
  letI : Mono s := koszulTransition_mono D p
  apply CanonicalTruncationComparison.quotient_homology_zero s n
  · exact (quasiIsoAt_iff_isIso_homologyMap _ _).1
      (transition_quasiIsoAt D p n (by omega))
  · by_cases hnext : n+1 ≤ (p : ℤ)
    · letI : IsIso (homologyMap s (n+1)) :=
        (quasiIsoAt_iff_isIso_homologyMap _ _).1
          (transition_quasiIsoAt D p (n+1) hnext)
      infer_instance
    · exact (high_homology_zero D p (n+1) (by omega)).mono _

/-- Only the new highest degree survives in the actual finite-stage
transition cokernel. -/
theorem homology_zero (p : ℕ) (n : ℤ) (hn : n ≠ ((p+1 : ℕ) : ℤ)) :
    IsZero ((quotient D p).homology n) := by
  by_cases hlow : n < ((p+1 : ℕ) : ℤ)
  · exact lower_homology_zero D p n hlow
  · letI := quotient_strictLE D p
    exact ((quotient D p).sc n).isZero_homology_of_isZero_X₂
      ((quotient D p).isZero_of_isStrictlyLE ((p+1 : ℕ) : ℤ) n (by omega))

/-- The actual cokernel projection identifies its highest homology with
the finite target's highest homology, retaining the original map. -/
theorem projection_isIso (p : ℕ) :
    IsIso (homologyMap (cokernel.π (koszulTransition D p)) ((p+1 : ℕ) : ℤ)) := by
  letI : Mono (koszulTransition D p) := koszulTransition_mono D p
  exact CanonicalTruncationComparison.quotient_projection_homology_iso
    (koszulTransition D p) ((p+1 : ℕ) : ℤ)
    (high_homology_zero D p _ (by omega)) (high_homology_zero D p _ (by omega))

end CodexAIGC.KoszulFiniteQuotientHomology

#print axioms CodexAIGC.KoszulFiniteQuotientHomology.transition_quasiIsoAt
#print axioms CodexAIGC.KoszulFiniteQuotientHomology.homology_zero
#print axioms CodexAIGC.KoszulFiniteQuotientHomology.projection_isIso
