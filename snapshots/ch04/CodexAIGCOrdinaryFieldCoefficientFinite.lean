import CodexAIGCRingOrdinaryCoefficientComparison
import CodexAIGCSimplicialCoefficientAdjointNormalization
import CodexAIGCScalarAdjointExtension
import CodexAIGCNativeScalarHomologyMate
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! The original ordinary coefficient morphism is invertible when its
source cohomology in the given degree is finite. The comparison is fixed
by the original map on simplex generators and by the chosen sheaf unit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite TopologicalSpace
open scoped Simplicial TensorProduct ChangeOfRings

namespace CodexAIGC.OrdinaryFieldCoefficientFinite

open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSingularCochains
open MixedHodge.ContinuousSingular MixedHodge.RingContinuousSingular
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.Comparison
open RingCochainCoefficient

variable (R S : Type) [Field R] [Field S] [Algebra R S] (T : TopCat.{0})

private abbrev σ := algebraMap R S
private abbrev adj := ModuleCat.extendRestrictScalarsAdj (σ R S)
private abbrev L := ModuleCat.extendScalars (σ R S)
private abbrev e := ComplexShape.embeddingUpNat

private theorem natural_adjoint :
    complexAdjoint (adj R S) (.up ℕ) ((singular (σ R S)).app (op T)) =
      SimplicialDualScalarMap.map R S (TopCat.toSSet.obj T) :=
  SimplicialCoefficientAdjointNormalization.adjoint R S (TopCat.toSSet.obj T)

theorem raw (hf : (σ R S).Flat) (k : ℤ)
    [Module.Finite R ((integerContinuousCochains R (M := T)).homology k)] :
    IsIso (integerRawCoefficientMate (σ R S) T k) := by
  let C := coefficientContinuousCochainComplex R (M := T)
  let D := coefficientContinuousCochainComplex S (M := T)
  cases k with
  | ofNat n =>
      let K := TopCat.toSSet.obj T
      let a := SimplicialDualScalarMap.map R S K
      haveI : Module.Finite R (C.homology n) :=
        Module.Finite.equiv (C.extendHomologyIso e (show e.f n = (n : ℤ) from rfl)).toLinearEquiv
      haveI : Module.Finite R ((dualChainCochainComplex (SimplicialChainScalarExtension.chains K R)).homology n) :=
        inferInstanceAs (Module.Finite R (C.homology n))
      letI : IsIso (homologyMap a n) := SimplicialDualScalarMap.homologyMap_isIso R S K n
      letI : IsIso (homologyMap (extendMap a e) (n : ℤ)) :=
        (quasiIsoAt_iff_isIso_homologyMap _ _).mp
          ((HomologicalComplex.quasiIsoAt_extendMap_iff a e (show e.f n = (n : ℤ) from rfl)).mpr
            ((quasiIsoAt_iff_isIso_homologyMap _ _).mpr inferInstance))
      letI := extendScalars_preservesHomology (σ R S) hf
      have h := NativeScalarHomologyMate.adjoint (σ R S) hf (.up ℤ)
        (integerRawCoefficient (σ R S) T) (n : ℤ)
      change integerRawCoefficientMate (σ R S) T (n : ℤ) = _ at h
      rw [integerRawCoefficient, ScalarAdjointExtension.adjoint,
        natural_adjoint, homologyMap_comp] at h
      exact h.symm ▸ (inferInstance : IsIso _)
  | negSucc n =>
      have hz (q : ℕ) : e.f q ≠ Int.negSucc n := by
        change (q : ℤ) ≠ Int.negSucc n
        omega
      have hC := ((C.extend e).sc (Int.negSucc n)).isZero_homology_of_isZero_X₂
        (C.isZero_extend_X e (Int.negSucc n) hz)
      have hD := ((D.extend e).sc (Int.negSucc n)).isZero_homology_of_isZero_X₂
        (D.isZero_extend_X e (Int.negSucc n) hz)
      exact ((L R S).map_isZero hC).isIso hD _

theorem ordinary [MetrizableSpace T] (hLC : LocallyContractibleSpace T)
    (hf : (σ R S).Flat) (k : ℤ)
    [Module.Finite R (ordinaryCohomology R T k)] :
    IsIso (ordinaryCoefficientComparison T (σ R S) hf k) := by
  let eR := rawCohomologyIsoOrdinary R hLC k
  let eS := rawCohomologyIsoOrdinary S hLC k
  letI : Module.Finite R ((integerContinuousCochains R (M := T)).homology k) :=
    Module.Finite.equiv eR.symm.toLinearEquiv
  letI : IsIso (integerRawCoefficientMate (σ R S) T k) := raw R S T hf k
  let a := (L R S).map eR.hom
  let b := ordinaryCoefficientComparison T (σ R S) hf k
  have h : a ≫ b = integerRawCoefficientMate (σ R S) T k ≫ eS.hom :=
    rawCohomologyIsoOrdinary_coefficient (σ R S) T hLC hf k
  letI : IsIso (a ≫ b) := h.symm ▸
    (inferInstance : IsIso (integerRawCoefficientMate (σ R S) T k ≫ eS.hom))
  exact IsIso.of_isIso_comp_left a b

end CodexAIGC.OrdinaryFieldCoefficientFinite

#print axioms CodexAIGC.OrdinaryFieldCoefficientFinite.raw
#print axioms CodexAIGC.OrdinaryFieldCoefficientFinite.ordinary
