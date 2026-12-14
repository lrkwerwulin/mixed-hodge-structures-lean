import CodexAIGCNativeHypercohomologyCokernelEpimorphism
import CodexAIGCNativeSheafHodgeQuotientLowerBound
import CodexAIGCNativeSheafHypercohomologyFiltration
import CodexAIGCNativeComplexDerivedGlobalSectionsLowerBound

/-! Prepared: the genuine native hypercohomology Hodge filtration has a
full lower end, derived from the actual quotient cone and degreewise bounds. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory CategoryTheory.Limits
open CodexAIGC.MixedHodge.NativeModuleSheaves
variable {X : TopCat}

theorem hypercohomologyHodgeStep_eventually_eq_top
    (C : CochainComplex.Plus (ModuleSheaf ℂ X))
    (F : Decreasing ℂ X C.obj) (n : ℤ) :
    ∃ p : ℤ, ∀ q : ℤ, q ≤ p → hypercohomologyHodgeStep C F n q = ⊤ := by
  obtain ⟨N, hN⟩ := C.property
  letI := hN
  obtain ⟨p, hp⟩ := hodgeQuotient_eventually_isStrictlyGE C.obj F N n
  refine ⟨p, fun q hqp => ?_⟩
  let f := hodgeInclusion C F q
  letI : Mono f.hom := by
    change Mono (F.step q).arrow
    infer_instance
  letI : (nativeBoundedCokernel ℂ X f).obj.IsStrictlyGE (n+1) := hp q hqp
  have hz := nativeHypercohomology_isZero_of_isStrictlyGE ℂ X
    (nativeBoundedCokernel ℂ X f) (n+1) n (by omega)
  let a := (nativeHypercohomologyFunctor ℂ X n).map
    ((CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X)).Q.map f)
  letI : Epi a := nativeHypercohomology_map_epi_of_cokernel_zero ℂ X f n hz
  exact LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective a).mp inferInstance)

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
