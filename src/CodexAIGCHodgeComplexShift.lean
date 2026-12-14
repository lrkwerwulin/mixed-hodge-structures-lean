import CodexAIGCHodgeComplexDegreeMaps
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory Complexification HomologicalComplex
namespace HodgeFilteredRationalCochainComplex

/-- Actual cochain shift with its unchanged Hodge indices. -/
def shiftOne (C : HodgeFilteredRationalCochainComplex.{u}) :
    HodgeFilteredRationalCochainComplex.{u} where
  complex := C.complex⟦(1:ℤ)⟧
  hodge i := C.hodge (i+1)
  hodge_preserves := by
    intro i j p
    rintro z ⟨x,hx,rfl⟩
    have h : (((C.complex⟦(1:ℤ)⟧).d i j).hom.baseChange ℂ) =
        -((C.complex.d (i+1) (j+1)).hom.baseChange ℂ) := by
      simp [CochainComplex.shiftFunctor_obj_d',show (1:ℤ).negOnePow=(-1) from rfl,
        Units.smul_def]
    erw [h,LinearMap.neg_apply]
    exact Submodule.neg_mem _ (C.hodge_preserves (i+1) (j+1) p ⟨x,hx,rfl⟩)

/-- The shift cohomology comparison is induced by mathlib's actual signed
short-complex isomorphism, with identity on the middle term. -/
def shiftOneDegreeIso (C : HodgeFilteredRationalCochainComplex.{u}) (n : ℤ) :
    DegreeIso C.shiftOne C n (n+1) where
  shortIso := (CochainComplex.shiftShortComplexFunctor' (ModuleCat.{u} ℚ) 1
    (n-1) n (n+1) (n+1-1) (n+1) (n+1+1) (by omega) (by omega) (by omega)).app C.complex
  hodge_step := by
    intro p
    have h : ((CochainComplex.shiftShortComplexFunctor' (ModuleCat.{u} ℚ) 1
      (n-1) n (n+1) (n+1-1) (n+1) (n+1+1) (by omega) (by omega) (by omega)).app C.complex).hom.τ₂ =
        𝟙 (C.complex.X (n+1)) := by
      simp [CochainComplex.shiftShortComplexFunctor',CochainComplex.shiftEval]
    change (C.hodge (n+1)).step p = ((C.hodge (n+1)).step p).comap
      ((((CochainComplex.shiftShortComplexFunctor' (ModuleCat.{u} ℚ) 1
        (n-1) n (n+1) (n+1-1) (n+1) (n+1+1) (by omega) (by omega) (by omega)).app C.complex).hom.τ₂).hom.baseChange ℂ)
    erw [h]
    erw [ModuleCat.hom_id,LinearMap.baseChange_id,Submodule.comap_id]

 theorem shiftOne_isRationalHodgeComplex (C : HodgeFilteredRationalCochainComplex.{u})
    (m : ℤ) (h : IsRationalHodgeComplex m C) : IsRationalHodgeComplex (m+1) C.shiftOne where
  bounded_below := by
    obtain ⟨N,hN⟩ := h.bounded_below
    letI := hN
    exact ⟨N-1,C.complex.isStrictlyGE_shift N 1 (N-1) (by omega)⟩
  finite_cohomology := by
    intro n
    letI := h.finite_cohomology (n+1)
    exact FiniteDimensional.of_injective (C.shiftOneDegreeIso n).cohomologyEquiv.toLinearMap
      (C.shiftOneDegreeIso n).cohomologyEquiv.injective
  strict_differential := by
    intro i p
    have hn : (((C.shiftOne.complex.d i (i+1)).hom.baseChange ℂ)) =
        -((C.complex.d (i+1) (i+1+1)).hom.baseChange ℂ) := by
      simp [shiftOne,CochainComplex.shiftFunctor_obj_d',
        show (1:ℤ).negOnePow=(-1) from rfl,Units.smul_def]
    change FilteredLinearMap.Strict _ ((C.hodge (i+1)).step p) ((C.hodge (i+1+1)).step p)
    rw [hn]
    change ((C.hodge (i+1)).step p).map (-((C.complex.d (i+1) (i+1+1)).hom.baseChange ℂ)) = _
    rw [Submodule.map_neg,LinearMap.range_neg]
    exact h.strict_differential (i+1) p
  pure_cohomology := by
    intro n p
    let e := C.shiftOneDegreeIso n
    rw [e.cohomologyHodge_step p,e.cohomologyHodge_step (m+1+n-p+1)]
    change IsCompl (((C.cohomologyHodge (n+1)).step p).comap
      (e.cohomologyEquiv.baseChange ℚ ℂ _ _).toLinearMap)
      (conjSubmodule (((C.cohomologyHodge (n+1)).step (m+1+n-p+1)).comap
        (e.cohomologyEquiv.baseChange ℚ ℂ _ _).toLinearMap))
    rw [conjSubmodule_comap_baseChangeEquiv]
    apply (Submodule.orderIsoMapComap (e.cohomologyEquiv.baseChange ℚ ℂ _ _)).symm.isCompl_iff.mp
    have hp := h.pure_cohomology (n+1)
    have hw : m+1+n = m+(n+1) := by omega
    rw [hw]
    exact hp p

end HodgeFilteredRationalCochainComplex
end CodexAIGC.MixedHodge





