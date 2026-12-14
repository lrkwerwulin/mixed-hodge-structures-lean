import CodexAIGCContinuousSingularGlobalSheafificationUnit
import CodexAIGCLocallyZeroSmoothCochainQuotient

/-! Genuine exactness of the locally-zero / raw continuous / sheaf sections
sequence. The established vanishing kernel and established surjectivity
provide its short exactness; acyclicity then proves the actual global
sheafification comparison is a quasi-isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
variable {M : Type} [TopologicalSpace M]

instance locallyZeroContinuousCochainInclusion_mono :
    Mono (locallyZeroContinuousCochainInclusion (M := M)) := by
  change Mono (NativeModuleCochainSubcomplex.inclusion _ _ _)
  infer_instance

lemma locallyZeroContinuousCochainInclusion_globalUnit :
    locallyZeroContinuousCochainInclusion (M := M) ≫
      continuousSingularGlobalSheafificationUnit (M := M) = 0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  ext x
  exact (continuousSingularGlobalSheafificationUnit_kernel n x.val).mpr x.2

def continuousSingularGlobalSheafificationShortComplex :
    ShortComplex (CochainComplex (ModuleCat ℝ) ℕ) :=
  ShortComplex.mk (locallyZeroContinuousCochainInclusion (M := M) )
    (continuousSingularGlobalSheafificationUnit (M := M) )
    (locallyZeroContinuousCochainInclusion_globalUnit )

lemma continuousSingularGlobalSheafificationShortComplex_exact :
    (continuousSingularGlobalSheafificationShortComplex (M := M) ).Exact := by
  apply HomologicalComplex.exact_of_degreewise_exact
  intro n
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  exact ⟨⟨x,(continuousSingularGlobalSheafificationUnit_kernel n x).mp hx⟩,rfl⟩

variable [MetrizableSpace M]

lemma continuousSingularGlobalSheafificationShortComplex_shortExact :
    (continuousSingularGlobalSheafificationShortComplex (M := M) ).ShortExact := by
  apply ShortComplex.ShortExact.mk' (continuousSingularGlobalSheafificationShortComplex_exact )
  · change Mono (locallyZeroContinuousCochainInclusion (M := M) )
    infer_instance
  · change Epi (continuousSingularGlobalSheafificationUnit (M := M) )
    infer_instance

instance continuousSingularGlobalSheafificationUnit_quasiIso :
    QuasiIso (continuousSingularGlobalSheafificationUnit (M := M) ) :=
  NativeModuleCochainQuotient.quasiIso_of_acyclic_first
    (continuousSingularGlobalSheafificationShortComplex_shortExact )
    (locallyZeroContinuousCochainComplex_acyclic )

end CodexAIGC.MixedHodge.ContinuousSingular
