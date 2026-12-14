import CodexAIGCNativeSheafHypercohomologyFiltration
import CodexAIGCNativeSheafHodgeUpperBound
import CodexAIGCNativeComplexDerivedGlobalSectionsLowerBound

/-! Prepared and unverified: the genuine hypercohomology Hodge filtration
has an actual zero upper end, derived from bounded-below support and finite
Hodge bounds in each degree. No hypercohomology vanishing is an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory CategoryTheory.Limits
variable {X : TopCat}

theorem hypercohomologyHodgeStep_eventually_eq_bot
    (C : CochainComplex.Plus (NativeModuleSheaves.ModuleSheaf ℂ X))
    (F : Decreasing ℂ X C.obj) (n : ℤ) :
    ∃ p : ℤ, ∀ q : ℤ, p ≤ q → hypercohomologyHodgeStep C F n q = ⊥ := by
  obtain ⟨N, hN⟩ := C.property
  letI := hN
  obtain ⟨p, hp⟩ := hodgeStep_eventually_isStrictlyGE C.obj F N n
  refine ⟨p, fun q hpq => ?_⟩
  letI : (boundedHodgeStep C F q).obj.IsStrictlyGE (n+1) := hp q hpq
  have hz := NativeModuleSheaves.nativeHypercohomology_isZero_of_isStrictlyGE
    ℂ X (boundedHodgeStep C F q) (n+1) n (by omega)
  have hm : (NativeModuleSheaves.nativeHypercohomologyFunctor ℂ X n).map
      ((CochainComplex.Plus.quasiIso (NativeModuleSheaves.ModuleSheaf ℂ X)).Q.map
        (hodgeInclusion C F q)) = 0 := hz.eq_of_src _ _
  unfold hypercohomologyHodgeStep
  rw [hm]
  simp

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData