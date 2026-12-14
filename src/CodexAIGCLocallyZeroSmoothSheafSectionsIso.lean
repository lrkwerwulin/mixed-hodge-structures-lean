import CodexAIGCSmoothSingularGlobalSheafificationQuasiIso

/-! The actual categorical quotient by locally-zero smooth cochains
is canonically the actual whole-open sheafification sections complex. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [ParacompactSpace M] [NormalSpace M]
  (I : ModelWithCorners ℝ E H)

def locallyZeroSmoothCochainQuotientSheafSectionsIso :
    locallyZeroSmoothCochainQuotient (M := M) I ≅
      smoothSingularSheafGlobalSectionsComplex (M := M) I :=
  (cokernelIsCokernel (locallyZeroSmoothCochainInclusion (M := M) I)).coconePointUniqueUpToIso
    (smoothSingularGlobalSheafificationShortComplex_shortExact (M := M) I).gIsCokernel

lemma locallyZeroSmoothCochainQuotientSheafSectionsIso_projection :
    locallyZeroSmoothCochainQuotientProjection (M := M) I ≫
      (locallyZeroSmoothCochainQuotientSheafSectionsIso (M := M) I).hom =
    smoothSingularGlobalSheafificationUnit (M := M) I := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel (locallyZeroSmoothCochainInclusion (M := M) I))
    (smoothSingularGlobalSheafificationShortComplex_shortExact (M := M) I).gIsCokernel
    WalkingParallelPair.one

end CodexAIGC.MixedHodge.SmoothSingular
