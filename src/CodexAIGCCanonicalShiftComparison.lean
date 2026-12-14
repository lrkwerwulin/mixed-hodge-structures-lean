import CodexAIGCSplitConnectingComparison
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory HomologicalComplex
namespace HodgeFilteredRationalCochainComplex
/-- The representative-based degree comparison is mathlib's canonical shift comparison. -/
theorem shiftOneDegreeIso_eq_canonical (C : HodgeFilteredRationalCochainComplex.{u}) (n : ℤ) :
    (C.shiftOneDegreeIso n).cohomologyEquiv.toLinearMap =
      (((HomologicalComplex.homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.up ℤ) 0).shiftIso
        1 n (n+1) (by omega)).hom.app C.complex).hom := by
  change (C.shiftOneDegreeIso n).cohomologyEquiv.toLinearMap =
    ((CochainComplex.ShiftSequence.shiftIso (ModuleCat.{u} ℚ) 1 n (n+1) (by omega)).hom.app C.complex).hom
  rw [CochainComplex.ShiftSequence.shiftIso_hom_app]
  apply ModuleCat.hom_ext_iff.mp
  change (C.shiftOne.complex.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).hom ≫
    ShortComplex.homologyMap (C.shiftOneDegreeIso n).shortIso.hom ≫
    (C.complex.homologyIsoSc' (n+1-1) (n+1) (n+1+1) (by simp) (by simp)).inv = _
  simp only [HomologicalComplex.homologyIsoSc',ShortComplex.homologyMapIso]
  rw [← ShortComplex.homologyMap_comp,← ShortComplex.homologyMap_comp]
  apply (cancel_epi (C.shiftOne.complex.sc n).homologyπ).mp
  apply (cancel_mono (C.complex.sc (n+1)).homologyι).mp
  simp only [Category.assoc,ShortComplex.π_homologyMap_ι]
  congr 2
end HodgeFilteredRationalCochainComplex
end CodexAIGC.MixedHodge

