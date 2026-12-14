import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.LinearAlgebra.Quotient.Basic
noncomputable section
namespace CodexAIGC.MixedHodge.RawIntegerTensorDiagnostic
open CategoryTheory

/-- Actual inclusion of the integer lattice into the rational vector space. -/
def integerInclusion : ℤ →ₗ[ℤ] ℚ := LinearMap.toSpanSingleton ℤ ℚ 1

@[simp] theorem integerInclusion_apply (z : ℤ) : integerInclusion z = (z : ℚ) := by
  simp [integerInclusion, LinearMap.toSpanSingleton_apply, zsmul_eq_mul]

def integerLattice : Submodule ℤ ℚ := LinearMap.range integerInclusion
abbrev RationalModuloInteger := ℚ ⧸ integerLattice

theorem integerInclusion_injective : Function.Injective integerInclusion := by
  intro a b h
  exact Int.cast_injective (by simpa only [integerInclusion_apply] using h)

theorem integerSequence_exact : Function.Exact integerInclusion integerLattice.mkQ := by
  apply LinearMap.exact_iff.mpr
  exact Submodule.ker_mkQ integerLattice

/-- The genuine exact three-term sequence Z -> Q -> Q/Z; no flatness claim is made. -/
def integerSequence : ShortComplex (ModuleCat ℤ) :=
  ModuleCat.shortComplexOfCompEqZero integerInclusion integerLattice.mkQ
    integerSequence_exact.linearMap_comp_eq_zero

theorem integerSequence_shortExact : integerSequence.ShortExact :=
  ModuleCat.shortComplex_shortExact _ integerSequence_exact integerInclusion_injective
    integerLattice.mkQ_surjective
end CodexAIGC.MixedHodge.RawIntegerTensorDiagnostic
