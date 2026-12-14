import CodexAIGCNativeSheafHodgeUpperBound
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! Prepared, unverified: low Hodge quotient complexes vanish through
any fixed degree, using only finite degreewise bounds. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory CategoryTheory.Limits
open CodexAIGC.MixedHodge.NativeModuleSheaves
variable {R : Type} [CommRing R] {X : TopCat}

theorem hodgeQuotient_eventually_isStrictlyGE
    (C : Complex R X) (F : Decreasing R X C) (N n : ℤ) [C.IsStrictlyGE N] :
    ∃ p : ℤ, ∀ q : ℤ, q ≤ p → (cokernel (F.step q).arrow).IsStrictlyGE (n+1) := by
  classical
  choose t ht using F.degree_lower
  obtain ⟨p, hp⟩ := ((Set.finite_Icc N n).image t).bddBelow
  refine ⟨p, fun q hqp => ?_⟩
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  let π := cokernel.π (F.step q).arrow
  letI : Epi π := by dsimp [π]; infer_instance
  letI : Epi (π.f i) := inferInstance
  by_cases hiN : i < N
  · exact IsZero.of_epi (π.f i) (C.isZero_of_isStrictlyGE N i hiN)
  · have hqt : q ≤ t i := le_trans hqp
      (hp ⟨i, ⟨by omega, by omega⟩, rfl⟩)
    let a := (Subobject.ofLE (F.step (t i)) (F.step q) (F.antitone hqt)).f i
    have ha : a ≫ (F.step q).arrow.f i = (F.step (t i)).arrow.f i := by
      simpa only [HomologicalComplex.comp_f] using
        congrArg (fun f => f.f i) (Subobject.ofLE_arrow (F.antitone hqt))
    letI : IsIso ((F.step (t i)).arrow.f i) := ht i
    letI : Epi ((F.step q).arrow.f i) := epi_of_epi_fac ha
    have hc : (F.step q).arrow.f i ≫ π.f i = 0 := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
        congrArg (fun f => f.f i) (cokernel.condition (F.step q).arrow)
    have hz : π.f i = 0 := by
      apply (cancel_epi ((F.step q).arrow.f i)).mp
      simpa using hc
    letI : Epi (0 : C.X i ⟶ (cokernel (F.step q).arrow).X i) := by
      rw [← hz]
      infer_instance
    exact IsZero.of_epi_zero (C.X i) ((cokernel (F.step q).arrow).X i)

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
