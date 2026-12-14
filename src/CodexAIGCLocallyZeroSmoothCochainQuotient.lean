import CodexAIGCLocallyZeroSmoothCochains

/-! The actual cokernel by locally zero smooth cochains computes native
smooth singular cohomology. This quotient is not identified here with
sheafified global sections. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge
namespace NativeModuleCochainQuotient
variable {R : Type} [CommRing R]
  {S : ShortComplex (CochainComplex (ModuleCat.{0} R) ℕ)}

lemma quasiIso_of_acyclic_first (hS : S.ShortExact) (hA : S.X₁.Acyclic) :
    QuasiIso S.g := by
  constructor
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hz : IsZero (S.X₁.homology n) :=
    (exactAt_iff_isZero_homology _ _).mp (hA n)
  letI : Mono (homologyMap S.g n) :=
    (hS.homology_exact₂ n).mono_g (hz.eq_of_src _ _)
  have hz' : IsZero (S.X₁.homology (n+1)) :=
    (exactAt_iff_isZero_homology _ _).mp (hA (n+1))
  letI : Epi (homologyMap S.g n) :=
    (hS.homology_exact₃ n (n+1) (by simp)).epi_f (hz'.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _
end NativeModuleCochainQuotient

namespace SmoothSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

instance locallyZeroSmoothCochainInclusion_mono :
    Mono (locallyZeroSmoothCochainInclusion (M := M) I) := by
  change Mono (NativeModuleCochainSubcomplex.inclusion _ _ _)
  infer_instance

def locallyZeroSmoothCochainQuotient : CochainComplex (ModuleCat.{0} ℝ) ℕ :=
  cokernel (locallyZeroSmoothCochainInclusion (M := M) I)

def locallyZeroSmoothCochainQuotientProjection :
    smoothSingularCochainComplex (M := M) I ⟶
      locallyZeroSmoothCochainQuotient (M := M) I :=
  cokernel.π (locallyZeroSmoothCochainInclusion I)

lemma locallyZeroSmoothCochainQuotientProjection_quasiIso :
    QuasiIso (locallyZeroSmoothCochainQuotientProjection (M := M) I) := by
  let S := ShortComplex.cokernelSequence (locallyZeroSmoothCochainInclusion (M := M) I)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.cokernelSequence_exact _)
    (by change Mono (locallyZeroSmoothCochainInclusion (M := M) I); infer_instance)
    (by change Epi (cokernel.π (locallyZeroSmoothCochainInclusion (M := M) I)); infer_instance)
  exact NativeModuleCochainQuotient.quasiIso_of_acyclic_first hS
    (locallyZeroSmoothCochainComplex_acyclic I)

end SmoothSingular
end CodexAIGC.MixedHodge
