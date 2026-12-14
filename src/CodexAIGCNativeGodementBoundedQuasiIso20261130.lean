import CodexAIGCNativeCanonicalGodementAugmentationQuasiIso
import CodexAIGCNativeSheafFilteredComplexData

/-! The actual total Godement functor preserves quasi-isomorphisms between
strictly bounded-below native sheaf complexes. The proof uses only the
existing bounded total augmentations and their naturality; no filtered
object or associated-graded construction is needed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 100000

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData.FilteredGodement

open NativeModuleSheaves NativeGodement

variable (R : Type) [CommRing R] (X : TopCat)

/-- Preservation of quasi-isomorphisms between the specified bounded-below
complexes follows from their bounded total augmentations, independently
of exactness as a functor between the abelian categories of complexes. -/
theorem map_quasiIso {K L : Complex R X}
    (hK : ∃ N : ℤ, K.IsStrictlyGE N) (hL : ∃ N : ℤ, L.IsStrictlyGE N)
    (u : K ⟶ L) [QuasiIso u] :
    QuasiIso ((totalResolutionFunctor R X).map u) := by
  let Kplus : CochainComplex.Plus (ModuleSheaf R X) := ⟨K, hK⟩
  let Lplus : CochainComplex.Plus (ModuleSheaf R X) := ⟨L, hL⟩
  let aK := ((nativeBoundedGodementTotalAugmentation R X).app Kplus).hom
  let aL := ((nativeBoundedGodementTotalAugmentation R X).app Lplus).hom
  letI : QuasiIso aK := nativeBoundedGodementTotalAugmentation_quasiIso R X Kplus
  letI : QuasiIso aL := nativeBoundedGodementTotalAugmentation_quasiIso R X Lplus
  have hn : u ≫ aL = aK ≫ (totalResolutionFunctor R X).map u :=
    (nativeGodementTotalAugmentation R X).naturality u
  letI : QuasiIso (aK ≫ (totalResolutionFunctor R X).map u) := by
    rw [← hn]
    infer_instance
  exact quasiIso_of_comp_left aK ((totalResolutionFunctor R X).map u)

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData.FilteredGodement
