import CodexAIGCPetersSteenbrinkCh04Sec02Geometry

/-! The shift of one in the Tate lattice multiplies the complex realization
by exactly one period, for any actual linear map in the basis coordinates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
namespace Sec02TateBranchPeriod

theorem map_realization (A B : TopCat) (k l w : ℤ)
    (g : ordinaryCohomology ℂ A k →ₗ[ℂ] ordinaryCohomology ℂ B l)
    (x : TwistedCohomology ℂ A k w) :
    twistComplexRealization B l (w+1)
      ((RationalTateTensor.basisEquiv ℂ (w+1) (ordinaryCohomology ℂ B l)).symm
        (g ((RationalTateTensor.basisEquiv ℂ w (ordinaryCohomology ℂ A k)) x))) =
      TateComplexLattice.periodBase • g (twistComplexRealization A k w x) := by
  let v := (RationalTateTensor.basisEquiv ℂ w (ordinaryCohomology ℂ A k)) x
  let e := RationalTateTensor.basisEquiv ℂ (w+1) (ordinaryCohomology ℂ B l)
  change TateComplexLattice.period (w+1) • (e (e.symm (g v))) =
    TateComplexLattice.periodBase • g (TateComplexLattice.period w • v)
  rw [e.apply_symm_apply]
  have h : TateComplexLattice.period 1 = TateComplexLattice.periodBase := by
    simp [TateComplexLattice.period]
  rw [map_smul, smul_smul, TateComplexLattice.period_add, h, mul_comm]

end Sec02TateBranchPeriod
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
