import CodexAIGCSmoothSingularGlobalSheafificationUnit
import CodexAIGCLocallyZeroSmoothCochainQuotient

/-! Genuine exactness of the locally-zero / raw smooth / sheaf sections
sequence. The established vanishing kernel and established surjectivity
provide its short exactness; acyclicity then proves the actual global
sheafification comparison is a quasi-isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

lemma locallyZeroSmoothCochainInclusion_globalUnit :
    locallyZeroSmoothCochainInclusion (M := M) I ≫
      smoothSingularGlobalSheafificationUnit (M := M) I = 0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  ext x
  exact (smoothSingularGlobalSheafificationUnit_kernel I n x.val).mpr x.2

def smoothSingularGlobalSheafificationShortComplex :
    ShortComplex (CochainComplex (ModuleCat ℝ) ℕ) :=
  ShortComplex.mk (locallyZeroSmoothCochainInclusion (M := M) I)
    (smoothSingularGlobalSheafificationUnit (M := M) I)
    (locallyZeroSmoothCochainInclusion_globalUnit I)

lemma smoothSingularGlobalSheafificationShortComplex_exact :
    (smoothSingularGlobalSheafificationShortComplex (M := M) I).Exact := by
  apply HomologicalComplex.exact_of_degreewise_exact
  intro n
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  exact ⟨⟨x,(smoothSingularGlobalSheafificationUnit_kernel I n x).mp hx⟩,rfl⟩

variable [ParacompactSpace M] [NormalSpace M]

lemma smoothSingularGlobalSheafificationShortComplex_shortExact :
    (smoothSingularGlobalSheafificationShortComplex (M := M) I).ShortExact := by
  apply ShortComplex.ShortExact.mk' (smoothSingularGlobalSheafificationShortComplex_exact I)
  · change Mono (locallyZeroSmoothCochainInclusion (M := M) I)
    infer_instance
  · change Epi (smoothSingularGlobalSheafificationUnit (M := M) I)
    infer_instance

instance smoothSingularGlobalSheafificationUnit_quasiIso :
    QuasiIso (smoothSingularGlobalSheafificationUnit (M := M) I) :=
  NativeModuleCochainQuotient.quasiIso_of_acyclic_first
    (smoothSingularGlobalSheafificationShortComplex_shortExact I)
    (locallyZeroSmoothCochainComplex_acyclic I)

end CodexAIGC.MixedHodge.SmoothSingular
