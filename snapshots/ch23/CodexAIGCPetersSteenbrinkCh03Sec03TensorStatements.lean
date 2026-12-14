import CodexAIGCGeneralCoefficientMixedHodgeComplex
import CodexAIGCFilteredMixedTensor
import CodexAIGCBifilteredTensor
import CodexAIGCCoefficientPureGrothendieckRing
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Peters–Steenbrink §3.3 Lemma 3.20 — genuine non-sheaf tensor complexes

The source, rationalized and native tensor complexes below use genuine
homological-complex total tensors over their *correct coefficient rings*.
The two filtered tensor products use the established genuine convolution
of the input W and F steps, not an independently stipulated filtration.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03
open CodexAIGC.MixedHodge CategoryTheory
open HomologicalComplex
variable (R : Subring ℝ) [IsNoetherianRing R]
  [CanonicalRationalization.HasField R]

/-- Original (possibly non-flat) R-module cochain total tensor, with the
actual Koszul sign built into mathlib's differential. -/
noncomputable def originalTotalTensor
    (H J : GeneralCoefficientMixedHodgeComplex R) :
    CochainComplex (ModuleCat R) ℤ :=
  HomologicalComplex.tensorObj H.source.complex J.source.complex

/-- Actual convolution-weighted total tensor over K=R⊗_Z Q. -/
noncomputable def rationalizedTotalTensor
    (H J : GeneralCoefficientMixedHodgeComplex R)
    (N M : ℤ)
    [H.rationalized.weighted.complex.IsStrictlyGE N]
    [J.rationalized.weighted.complex.IsStrictlyGE M] :
    WeightedCochainComplex (CanonicalRationalization.Carrier R) :=
  H.rationalized.weighted.tensor J.rationalized.weighted N M

/-- Actual complex bifiltered W⊗W and F⊗F tensor over ℂ. -/
noncomputable def nativeTotalTensor
    (H J : GeneralCoefficientMixedHodgeComplex R) (N M : ℤ)
    [H.native.bifiltered.complex.IsStrictlyGE N]
    [J.native.bifiltered.complex.IsStrictlyGE M] :
    BifilteredCochainComplex ℂ :=
  H.native.bifiltered.tensor J.native.bifiltered N M

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03
