import CodexAIGCCochainCohomologySubspaces
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-! Prepared, unverified: actual Hn of a subcomplex maps onto the native
cycle/projection image of its term range. Injectivity of the inclusion
lifts cycles; differential strictness, finite dimension, and purity are
not used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
namespace CodexAIGC.MonicCochainHomologyRange
open MixedHodge MixedHodge.CochainCohomologySubspaces
open CategoryTheory HomologicalComplex
variable {K : Type u} [Field K]

lemma homologyMap_range_eq_inducedSubspace
    {C D : CochainComplex (ModuleCat.{u} K) ℤ} (f : C ⟶ D) [Mono f] (n : ℤ) :
    LinearMap.range (homologyMap f n).hom =
      inducedSubspace D n (LinearMap.range (f.f n).hom) := by
  let fw := zeroMap C D f
  have hp := fw.cohomologyLinear_projection n
  rw [fw.cohomologyLinear_eq_homologyMap n] at hp
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    obtain ⟨c, rfl⟩ := (CochainDirectSum.zeroWeighted C).cohomologyProjection_surjective n x
    refine ⟨fw.cochainCyclesLinear n c, ?_, ?_⟩
    · exact ⟨c.val, rfl⟩
    · exact (congrArg (fun t => t c) hp).symm
  · rintro y ⟨z, hz, rfl⟩
    obtain ⟨v, hv⟩ := hz
    have hcycle : (C.d n (n+1)).hom v = 0 := by
      have hi := (ModuleCat.mono_iff_injective (f.f (n+1))).mp (inferInstance : Mono (f.f (n+1)))
      apply hi
      change (f.f (n+1)).hom ((C.d n (n+1)).hom v) = (f.f (n+1)).hom 0
      have hc := congrArg (fun m => m.hom v) (f.comm n (n+1)).symm
      change (f.f (n+1)).hom ((C.d n (n+1)).hom v) =
        (D.d n (n+1)).hom ((f.f n).hom v) at hc
      rw [hc, hv, map_zero]
      exact z.property
    let c : (CochainDirectSum.zeroWeighted C).cochainCycles n := ⟨v, hcycle⟩
    have he : fw.cochainCyclesLinear n c = z := by
      apply Subtype.ext
      exact hv
    refine ⟨(CochainDirectSum.zeroWeighted C).cohomologyProjection n c, ?_⟩
    have h := congrArg (fun t => t c) hp
    change (homologyMap f n).hom ((CochainDirectSum.zeroWeighted C).cohomologyProjection n c) =
      (CochainDirectSum.zeroWeighted D).cohomologyProjection n (fw.cochainCyclesLinear n c) at h
    rw [he] at h
    exact h

end CodexAIGC.MonicCochainHomologyRange
