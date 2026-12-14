import CodexAIGCCanonicalCoefficientFlatness
import Mathlib.RingTheory.Localization.FractionRing

/-! For the pure complexes in Chapter 2, complex scalars are flat over
any real subring. Passing to the fraction field avoids imposing that
the rationalization itself be a field. -/

noncomputable section

namespace CodexAIGC.MixedHodge

theorem realSubring_complex_flat (R : Subring ℝ) : Module.Flat R ℂ := by
  letI : FaithfulSMul R ℂ :=
    (faithfulSMul_iff_algebraMap_injective R ℂ).mpr
      ((algebraMap ℝ ℂ).injective.comp Subtype.val_injective)
  letI : Algebra (FractionRing R) ℂ := FractionRing.liftAlgebra R ℂ
  letI : IsScalarTower R (FractionRing R) ℂ := FractionRing.isScalarTower_liftAlgebra R ℂ
  letI : Module.Flat R (FractionRing R) := IsLocalization.flat (FractionRing R) (nonZeroDivisors R)
  letI : Module.Free (FractionRing R) ℂ := Module.Free.of_divisionRing (FractionRing R) ℂ
  letI : Module.Flat (FractionRing R) ℂ := Module.Flat.of_free
  exact Module.Flat.trans R (FractionRing R) ℂ

theorem realSubring_complex_algebraMap_flat (R : Subring ℝ) : (algebraMap R ℂ).Flat :=
  RingHom.flat_algebraMap_iff.mpr (realSubring_complex_flat R)

end CodexAIGC.MixedHodge
