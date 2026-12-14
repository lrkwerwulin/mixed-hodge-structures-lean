import CodexAIGCPetersSteenbrinkCh04Sec01Statements
import CodexAIGCNativeCanonicalGodementWeightedFrontend
import CodexAIGCNativeGodementHypercohomologyImages
import CodexAIGCCochainCohomologySubspaces
import CodexAIGCModuleSubcomplexRangeRestrictionTransport
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.HomologicalComplexLimits

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.HypercohomologyWeight
open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
  MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ExactFunctorFiltrations
  MixedHodge.ModuleSubcomplexFiltrations
variable {K : Type} [Field K] {X : TopCat}

private theorem homologyMap_range_eq_inducedSubspace
    {C D : CochainComplex (ModuleCat K) ℤ} (f : C ⟶ D) [Mono f] (n : ℤ) :
    LinearMap.range (homologyMap f n).hom =
      CochainCohomologySubspaces.inducedSubspace D n (LinearMap.range (f.f n).hom) := by
  let fw := CochainCohomologySubspaces.zeroMap C D f
  have hp := fw.cohomologyLinear_projection n
  rw [fw.cohomologyLinear_eq_homologyMap n] at hp
  apply le_antisymm
  · rintro y ⟨x,rfl⟩
    obtain ⟨c,rfl⟩ := (CochainDirectSum.zeroWeighted C).cohomologyProjection_surjective n x
    refine ⟨fw.cochainCyclesLinear n c,?_,?_⟩
    · exact ⟨c.val,rfl⟩
    · exact (congrArg (fun t => t c) hp).symm
  · rintro y ⟨z,hz,rfl⟩
    obtain ⟨v,hv⟩ := hz
    have hcycle : (C.d n (n+1)).hom v = 0 := by
      have hi := (ModuleCat.mono_iff_injective (f.f (n+1))).mp
        (inferInstance : Mono (f.f (n+1)))
      apply hi
      change (f.f (n+1)).hom ((C.d n (n+1)).hom v) = (f.f (n+1)).hom 0
      have hc := congrArg (fun m => m.hom v) (f.comm n (n+1)).symm
      change (f.f (n+1)).hom ((C.d n (n+1)).hom v) =
        (D.d n (n+1)).hom ((f.f n).hom v) at hc
      rw [hc,hv,map_zero]
      exact z.property
    let c : (CochainDirectSum.zeroWeighted C).cochainCycles n := ⟨v,hcycle⟩
    have he : fw.cochainCyclesLinear n c = z := by
      apply Subtype.ext
      exact hv
    refine ⟨(CochainDirectSum.zeroWeighted C).cohomologyProjection n c,?_⟩
    have h := congrArg (fun t => t c) hp
    simp only [LinearMap.comp_apply] at h
    rw [he] at h
    exact h

def model (C : CochainComplex.Plus (ModuleSheaf K X)) (W : Increasing K X C.obj) :
    BoundedFiltered K X := ⟨C.obj,C.property,W⟩

def weight (C : CochainComplex.Plus (ModuleSheaf K X)) (W : Increasing K X C.obj)
    (n : ℤ) : IncreasingFiltration K (hypercohomology K X C n) :=
  let H := (model C W).canonicalGodementWeighted.weighted.cohomologyWeight n
  let e := nativeGodementHypercohomologyComputedIso K X C n
  H.comap e.hom.hom e.toLinearEquiv.injective

theorem weight_step (C : CochainComplex.Plus (ModuleSheaf K X))
    (W : Increasing K X C.obj) (n a : ℤ) :
    (weight C W n).step a = hypercohomologyImage C (W.step a) n := by
  let e := nativeGodementHypercohomologyComputedIso K X C n
  let B := model C W
  let D := B.canonicalGodementWeighted.weighted
  have hi : Function.Injective e.hom.hom := e.toLinearEquiv.injective
  have hs : Function.Surjective e.hom.hom := e.toLinearEquiv.surjective
  apply Submodule.map_injective_of_injective hi
  change ((D.cohomologyWeight n).step a |>.comap e.hom.hom).map e.hom.hom =
    (hypercohomologyImage C (W.step a) n).map e.hom.hom
  rw [Submodule.map_comap_eq_of_surjective hs]
  rw [show (hypercohomologyImage C (W.step a) n).map e.hom.hom =
      LinearMap.range (homologyMap
        ((nativeGodementSectionsComplexFunctor K X).map (W.step a).arrow) n).hom from
    nativeGodementHypercohomology_range_map K X
      (ObjectProperty.homMk (W.step a).arrow : subcomplexPlus C (W.step a) ⟶ C) n]
  rw [homologyMap_range_eq_inducedSubspace]
  change CochainCohomologySubspaces.inducedSubspace D.complex n
    (termRange (mappedSubobject (nativeGodementSectionsComplexFunctor K X) (W.step a)) n) = _
  rw [mappedTermRange_eq_range]
  rfl

end CodexAIGC.HypercohomologyWeight
